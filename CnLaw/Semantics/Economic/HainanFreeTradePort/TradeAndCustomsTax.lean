import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《中华人民共和国海南自由贸易港法》“一线放开、二线管住”贸易与关税/基金规则（第13、14、16、26、28、29条）

- **正式法名**：《中华人民共和国海南自由贸易港法》（`cn_05_062`）
- **法源版本**：2021年6月10日第十三届全国人民代表大会常务委员会第二十九次会议通过，自公布之日起施行（`2021-06-10`）
- **官方发布**：中国人大网 `http://www.npc.gov.cn/npc/c2/c30834/202106/t20210610_311889.html`（已与仓库固定镜像 `lexifina/china-law@8cfb75cf` 逐字核对一致）
- **阅读导航**：
  1. 第13条第1款：境外与海南自由贸易港之间（“一线”）货物、物品自由进出与禁止/限制清单例外；
  2. 第14条第1—2款：海南自由贸易港与内地之间（“二线”）货物、物品、运输工具双向监管矩阵；
  3. 第16条：货物进入海南自由贸易港“径予放行”及检验检疫/许可证件管理两项法定排除；
  4. 第26条：海南自由贸易港自主减征、免征、缓征政府性基金与生态补偿性质绝对排除；
  5. 第28条第1—3款：全岛封关运作、简并税制前后“一线”进口关税与离境出口应税商品关税；
  6. 第29条第1—3款：“二线”货物进出税收（含鼓励类产业企业加工增值免征关税的精确整数判定、内地入港退还增值税与消费税、离岛旅客免税物品封关前后制度切换）。

## 共用计算口径与模型边界
- 加工增值比例采用整数“分”（`Nat`）与正分母交叉相乘精确判定。仅鼓励类产业企业生产的含进口料件货物需计算比例，料件总价或门槛分母为零时该分支返回 `none`。
- 第29条第1款法律原文仅写“加工增值达到一定比例”而未设定具体数值；本模型将法定比例参数化为 `thresholdNum / thresholdDen`，并在回归样例中对照配套规范（财关税〔2025〕12号、海关总署公告2025年第158号）的 30% 门槛与临界值。
- 第29条第1款但书仅明文规定“免征关税”，未免除进口环节增值税与消费税，本模型以 `tariffExemptOnly` 显性区分，不静默扩大免税范围。
- 本模型仅刻画法律条文的规范结构与边界条件；具体商品是否列入各类清单、企业是否属鼓励类产业、封关运作具体日期与个案价格核定均属需外部核定的事实。
-/

namespace CnLaw.Semantics.Economic.HainanFreeTradePort.TradeAndCustomsTax

open CnLaw CnLaw.LawSource CnLaw.Interpretation

/-! ## 第13条第1款：境外与海南自由贸易港之间（“一线”）自由进出与清单例外 -/

@[legal_source] def srcArt13p1 : SourceText where
  provision := ⟨.registered "cn_05_062", "2021-06-10", 13, "1"⟩
  quotation := "在境外与海南自由贸易港之间，货物、物品可以自由进出，海关依法进行监管，列入海南自由贸易港禁止、限制进出口货物、物品清单的除外。"

/-- 第13条第1款明列的“一线”进出对象：货物、物品（不含运输工具）。 -/
@[legal_model, legal_non_action] inductive FirstLineObject where
  | goods
  | articles
  deriving DecidableEq, Repr

/-- 第13条第1款是否列入禁止、限制进出口清单的事实状态。 -/
@[legal_model, legal_non_action] inductive FirstLineListStatus where
  | notListed
  | restrictedOrProhibited
  deriving DecidableEq, Repr

attribute [legal_auxiliary "未列入禁止、限制进出口清单的常规前提状态，用于对照第13条第1款但书例外"]
  FirstLineListStatus.notListed

/-- 第13条第1款“一线”进出管理结果。 -/
@[legal_model, legal_non_action] inductive FirstLineAccess where
  | freeEntryExitUnderSupervision
  | restrictedByList
  deriving DecidableEq, Repr

@[legal_model] def firstLineObjects : List FirstLineObject := [.goods, .articles]

@[legal_model] def firstLineObjectsBinding : LegalModel (List FirstLineObject) :=
  ⟨{ source := srcArt13p1
     methods := [.literal]
     conclusion := "第13条第1款明列适用于“一线”自由进出规则的两类对象：货物与物品。"
     scopeNote := "仅限境外与海南自由贸易港之间；运输工具另见第14条及海关监管规范。" },
   firstLineObjects⟩

@[legal_model] def firstLineObjectsMapping : LegalModel.EnumerationMapping firstLineObjectsBinding :=
  { entries := [("货物", [.goods]), ("物品", [.articles])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def firstLineListExceptionsBinding : LegalModel (List FirstLineListStatus) :=
  ⟨{ source := srcArt13p1
     methods := [.literal]
     conclusion := "列入海南自由贸易港禁止、限制进出口货物、物品清单构成第13条第1款的法定除外情形。"
     scopeNote := "清单具体内容由国务院商务主管部门会同国务院有关部门和海南省依第13条第2款制定。" },
   [.restrictedOrProhibited]⟩

@[legal_model] def firstLineListExceptionsMapping :
    LegalModel.EnumerationMapping firstLineListExceptionsBinding :=
  { entries := [("禁止、限制进出口货物、物品清单", [.restrictedOrProhibited])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def firstLineAccessOutcomesBinding : LegalModel (List FirstLineAccess) :=
  ⟨{ source := srcArt13p1
     methods := [.literal]
     conclusion := "第13条第1款区分未入清单的“自由进出，海关依法进行监管”与列入清单的“除外”受限两类法律后果。"
     scopeNote := "仅判断原则自由进出与清单除外之分，不替代具体禁限措施或口岸检疫决定。" },
   [.freeEntryExitUnderSupervision, .restrictedByList]⟩

@[legal_model] def firstLineAccessOutcomesMapping :
    LegalModel.EnumerationMapping firstLineAccessOutcomesBinding :=
  { entries :=
      [("自由进出，海关依法进行监管", [.freeEntryExitUnderSupervision]),
       ("列入海南自由贸易港禁止、限制进出口货物、物品清单的除外", [.restrictedByList])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第13条第1款“一线”进出判定规则。 -/
@[legal_model] def firstLineAccess (_obj : FirstLineObject) (listStatus : FirstLineListStatus) :
    FirstLineAccess :=
  match listStatus with
  | .notListed => .freeEntryExitUnderSupervision
  | .restrictedOrProhibited => .restrictedByList

@[legal_model] def firstLineAccessModel :
    LegalModel (FirstLineObject → FirstLineListStatus → FirstLineAccess) :=
  ⟨{ source := srcArt13p1
     methods := [.literal]
     conclusion := "境外与海南自由贸易港之间的货物、物品，未列入禁止或限制清单的，可以自由进出并接受海关依法监管；列入清单的适用除外限制。"
     scopeNote := "不判断具体清单编目合法性或个案海关查验结果。"
     externalFacts := ["待核定具体货物或物品是否列入现行禁止、限制进出口清单。"] },
   firstLineAccess⟩

/-- 第13条第1款全称定理：货物、物品可否在“一线”自由进出，当且仅当其未列入禁止、限制进出口清单。 -/
theorem firstLine_free_iff (obj : FirstLineObject) (s : FirstLineListStatus) :
    firstLineAccess obj s = .freeEntryExitUnderSupervision ↔ s = .notListed := by
  cases s <;> simp [firstLineAccess]

/-- 第13条第1款但书定理：凡列入禁止、限制清单的货物或物品，均不得适用自由进出。 -/
theorem firstLine_list_blocks_free (obj : FirstLineObject) :
    firstLineAccess obj .restrictedOrProhibited = .restrictedByList := by
  rfl

/-! ## 第14条第1—2款：海南自由贸易港与内地之间（“二线”）双向监管矩阵 -/

@[legal_source] def srcArt14p1 : SourceText where
  provision := ⟨.registered "cn_05_062", "2021-06-10", 14, "1"⟩
  quotation := "货物由海南自由贸易港进入境内其他地区（以下简称内地），原则上按进口规定办理相关手续。物品由海南自由贸易港进入内地，按规定进行监管。对海南自由贸易港前往内地的运输工具，简化进口管理。"

@[legal_source] def srcArt14p2 : SourceText where
  provision := ⟨.registered "cn_05_062", "2021-06-10", 14, "2"⟩
  quotation := "货物、物品以及运输工具由内地进入海南自由贸易港，按国内流通规定管理。"

/-- 第14条明列的“二线”进出三类对象：货物、物品、运输工具。 -/
@[legal_model, legal_non_action] inductive SecondLineObject where
  | goods
  | articles
  | transportMeans
  deriving DecidableEq, Repr

/-- 第14条区分的两个“二线”流向：自贸港→内地、内地→自贸港。 -/
@[legal_model, legal_non_action] inductive SecondLineDirection where
  | portToMainland
  | mainlandToPort
  deriving DecidableEq, Repr

/-- 第14条规定的四类“二线”监管口径。 -/
@[legal_model, legal_non_action] inductive SecondLineRegime where
  | importProceduresInPrinciple
  | regulatedByRules
  | simplifiedImportManagement
  | domesticCirculation
  deriving DecidableEq, Repr

@[legal_model] def secondLineObjectsBinding : LegalModel (List SecondLineObject) :=
  ⟨{ source := srcArt14p2
     methods := [.literal]
     conclusion := "第14条规范的“二线”进出对象明确列举为货物、物品以及运输工具三类。"
     scopeNote := "仅限海南自由贸易港与境内其他地区（内地）之间的进出对象分类。" },
   [.goods, .articles, .transportMeans]⟩

@[legal_model] def secondLineObjectsMapping :
    LegalModel.EnumerationMapping secondLineObjectsBinding :=
  { entries := [("货物", [.goods]), ("物品", [.articles]), ("运输工具", [.transportMeans])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def secondLineDirectionsBinding : LegalModel (List SecondLineDirection) :=
  ⟨{ source := srcArt14p1
     methods := [.literal, .systematic]
     conclusion := "第14条第1款与第2款分别规范由海南自由贸易港进入内地与由内地进入海南自由贸易港两个方向。"
     scopeNote := "不涵盖境外与海南自由贸易港之间的“一线”流向。"
     supporting := [⟨srcArt14p2, .relatedProvision, "第14条第2款规定内地进入自贸港方向。"⟩] },
   [.portToMainland, .mainlandToPort]⟩

@[legal_model] def secondLineDirectionsMapping :
    LegalModel.EnumerationMapping secondLineDirectionsBinding :=
  { entries :=
      [("由海南自由贸易港进入境内其他地区", [.portToMainland]),
       ("由内地进入海南自由贸易港", [.mainlandToPort])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def secondLineRegimesBinding : LegalModel (List SecondLineRegime) :=
  ⟨{ source := srcArt14p1
     methods := [.literal, .systematic]
     conclusion := "第14条对三类对象在两个方向上分别确立原则上按进口规定办理手续、按规定监管、简化进口管理与按国内流通规定管理四种口径。"
     scopeNote := "具体进出办法由国务院有关部门会同海南省依第14条第3款制定。"
     supporting := [⟨srcArt14p2, .relatedProvision, "第14条第2款确立内地进入自贸港的国内流通口径。"⟩] },
   [.importProceduresInPrinciple, .regulatedByRules, .simplifiedImportManagement, .domesticCirculation]⟩

@[legal_model] def secondLineRegimesMapping :
    LegalModel.EnumerationMapping secondLineRegimesBinding :=
  { entries :=
      [("原则上按进口规定办理相关手续", [.importProceduresInPrinciple]),
       ("按规定进行监管", [.regulatedByRules]),
       ("简化进口管理", [.simplifiedImportManagement]),
       ("按国内流通规定管理", [.domesticCirculation])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第14条第1—2款“二线”监管口径矩阵。 -/
@[legal_model] def secondLineRegime : SecondLineObject → SecondLineDirection → SecondLineRegime
  | .goods, .portToMainland => .importProceduresInPrinciple
  | .articles, .portToMainland => .regulatedByRules
  | .transportMeans, .portToMainland => .simplifiedImportManagement
  | _, .mainlandToPort => .domesticCirculation

@[legal_model] def secondLineRegimeModel :
    LegalModel (SecondLineObject → SecondLineDirection → SecondLineRegime) :=
  ⟨{ source := srcArt14p1
     methods := [.literal, .systematic]
     conclusion := "自贸港进入内地时，货物、物品、运输工具分别适用三种不同口径；内地进入自贸港时，三类对象统一按国内流通规定管理。"
     scopeNote := "仅刻画第14条第1、2款的法定监管分类；货物税收例外见第29条。"
     supporting := [⟨srcArt14p2, .relatedProvision, "第14条第2款统一规定内地进入自贸港按国内流通规定管理。"⟩] },
   secondLineRegime⟩

/-- 第14条第2款全称定理：不论货物、物品还是运输工具，由内地进入自贸港一律按国内流通规定管理。 -/
theorem secondLine_mainlandToPort_domestic (obj : SecondLineObject) :
    secondLineRegime obj .mainlandToPort = .domesticCirculation := by
  cases obj <;> rfl

/-- 第14条第1款对象分化定理：由自贸港进入内地时，货物、物品、运输工具三类对象适用互不相同的监管口径。 -/
theorem secondLine_portToMainland_distinct :
    secondLineRegime .goods .portToMainland ≠ secondLineRegime .articles .portToMainland ∧
    secondLineRegime .goods .portToMainland ≠ secondLineRegime .transportMeans .portToMainland ∧
    secondLineRegime .articles .portToMainland ≠ secondLineRegime .transportMeans .portToMainland := by
  decide

/-- 第14条双向不对称定理：对任意对象，自贸港进入内地与内地进入自贸港的监管口径均不相同。 -/
theorem secondLine_direction_asymmetry (obj : SecondLineObject) :
    secondLineRegime obj .portToMainland ≠ secondLineRegime obj .mainlandToPort := by
  cases obj <;> decide

/-! ## 第16条：货物进入海南自由贸易港“径予放行”及两项法定排除 -/

@[legal_source] def srcArt16 : SourceText where
  provision := ⟨.registered "cn_05_062", "2021-06-10", 16, "1"⟩
  quotation := "海南自由贸易港实行通关便利化政策，简化货物流转流程和手续。除依法需要检验检疫或者实行许可证件管理的货物外，货物进入海南自由贸易港，海关按照有关规定径予放行，为市场主体提供通关便利服务。"

/-- 第16条明列排除“径予放行”的两类法定情形。 -/
@[legal_model, legal_non_action] inductive ReleaseExclusion where
  | inspectionQuarantine
  | licenseControl
  deriving DecidableEq, Repr

/-- 第16条货物进入海南自由贸易港的放行模式。 -/
@[legal_model, legal_non_action] inductive ClearanceDecision where
  | directRelease
  | standardClearanceRequired
  deriving DecidableEq, Repr

attribute [legal_auxiliary "第16条但书排除径予放行时的常规通关兜底结果"]
  ClearanceDecision.standardClearanceRequired

/-- 货物进入海南自由贸易港时是否触发两项法定排除条件的输入事实。 -/
@[legal_model] structure EntryClearanceInput where
  needsInspectionQuarantine : Bool
  underLicenseControl : Bool
  deriving DecidableEq, Repr

@[legal_model] def releaseExclusionsBinding : LegalModel (List ReleaseExclusion) :=
  ⟨{ source := srcArt16
     methods := [.literal]
     conclusion := "第16条明列依法需要检验检疫与实行许可证件管理两项不得径予放行的排除事由。"
     scopeNote := "仅限法律第16条明文；海关总署公告2025年第172号另规定保税/零关税货物范围及14日入账等配套要求。" },
   [.inspectionQuarantine, .licenseControl]⟩

@[legal_model] def releaseExclusionsMapping :
    LegalModel.EnumerationMapping releaseExclusionsBinding :=
  { entries :=
      [("依法需要检验检疫", [.inspectionQuarantine]),
       ("实行许可证件管理", [.licenseControl])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def clearanceDecisionsBinding : LegalModel (List ClearanceDecision) :=
  ⟨{ source := srcArt16
     methods := [.literal]
     conclusion := "不符合排除情形的货物进入海南自由贸易港时，海关按照有关规定径予放行。"
     scopeNote := "不替代海关按风险管理实施的后续监管或查检。" },
   [.directRelease]⟩

@[legal_model] def clearanceDecisionsMapping :
    LegalModel.EnumerationMapping clearanceDecisionsBinding :=
  { entries := [("径予放行", [.directRelease])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 汇总个案货物触发的第16条排除事由列表。 -/
@[legal_model] def activeReleaseExclusions (x : EntryClearanceInput) : List ReleaseExclusion :=
  (if x.needsInspectionQuarantine then [.inspectionQuarantine] else []) ++
  (if x.underLicenseControl then [.licenseControl] else [])

/-- 第16条货物进入海南自由贸易港是否适用“径予放行”的判定函数。 -/
@[legal_model] def entryClearanceDecision (x : EntryClearanceInput) : ClearanceDecision :=
  if (activeReleaseExclusions x).isEmpty then
    .directRelease
  else
    .standardClearanceRequired

@[legal_model] def entryClearanceModel : LegalModel (EntryClearanceInput → ClearanceDecision) :=
  ⟨{ source := srcArt16
     methods := [.literal]
     conclusion := "货物进入海南自由贸易港，仅在不触发检验检疫且不实行许可证件管理两项排除事由时，方适用径予放行；任一排除事由成立均须走常规通关。"
     scopeNote := "仅刻画第16条法定排除门槛；配套规章（如海关总署公告2025年第172号）对适用货类及14日入账的细化要求需另行核验。"
     externalFacts := ["待核定货物是否依法需要检验检疫以及是否实行许可证件管理。"] },
   entryClearanceDecision⟩

/-- 第16条全称定理：适用径予放行当且仅当两项法定排除条件均不成立。 -/
theorem directRelease_iff (x : EntryClearanceInput) :
    entryClearanceDecision x = .directRelease ↔
      x.needsInspectionQuarantine = false ∧ x.underLicenseControl = false := by
  cases x with
  | mk q l =>
    cases q <;> cases l <;> simp [entryClearanceDecision, activeReleaseExclusions]

/-- 第16条单因排除定理：只要需要检验检疫或实行许可证件管理之一成立，即不得径予放行。 -/
theorem either_exclusion_blocks_directRelease (x : EntryClearanceInput) :
    (x.needsInspectionQuarantine = true ∨ x.underLicenseControl = true) →
      entryClearanceDecision x = .standardClearanceRequired := by
  intro h
  cases x with
  | mk q l =>
    cases q <;> cases l <;> simp_all [entryClearanceDecision, activeReleaseExclusions]

/-! ## 第26条：政府性基金自主减征、免征、缓征与生态补偿性质排除 -/

@[legal_source] def srcArt26 : SourceText where
  provision := ⟨.registered "cn_05_062", "2021-06-10", 26, "1"⟩
  quotation := "海南自由贸易港可以根据发展需要，自主减征、免征、缓征除具有生态补偿性质外的政府性基金。"

/-- 第26条明列的三类政府性基金自主调控动作：减征、免征、缓征。 -/
@[legal_model, legal_action] inductive FundReliefAction where
  | reduce
  | exempt
  | defer
  deriving DecidableEq, Repr

/-- 政府性基金是否具有生态补偿性质的分类。 -/
@[legal_model, legal_non_action] inductive FundNature where
  | general
  | ecologicalCompensation
  deriving DecidableEq, Repr

attribute [legal_auxiliary "非具有生态补偿性质的一般政府性基金状态，用于对照第26条排除范围"]
  FundNature.general

@[legal_model] def fundReliefActionsBinding : LegalModel (List FundReliefAction) :=
  ⟨{ source := srcArt26
     methods := [.literal]
     conclusion := "第26条明列海南自由贸易港对非生态补偿性质政府性基金可自主实施的三类措施：减征、免征、缓征。"
     scopeNote := "仅限政府性基金，不包含税收减免权限；不含具有生态补偿性质的基金。" },
   [.reduce, .exempt, .defer]⟩

@[legal_model] def fundReliefActionsMapping :
    LegalModel.EnumerationMapping fundReliefActionsBinding :=
  { entries := [("减征", [.reduce]), ("免征", [.exempt]), ("缓征", [.defer])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def fundReliefActionConcepts :
    LegalModel (FundReliefAction → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  ⟨{ source := srcArt26
     methods := [.literal]
     conclusion := "减征、免征、缓征在本条语境下均表现为依发展需要自主决定并采取政府性基金调控措施。"
     scopeNote := "跨专题动作概念适配不扩大至生态补偿性质基金，亦不推定具体审批主体。" },
   fun
   | .reduce => [.decide, .takeMeasure]
   | .exempt => [.decide, .takeMeasure]
   | .defer => [.decide, .takeMeasure]⟩

@[legal_model] def excludedFundNatureBinding : LegalModel (List FundNature) :=
  ⟨{ source := srcArt26
     methods := [.literal]
     conclusion := "具有生态补偿性质的政府性基金被第26条明文排除在自主减征、免征、缓征范围之外。"
     scopeNote := "具体某项政府性基金是否具有生态补偿性质，须结合该基金设立依据与财政部目录核定。" },
   [.ecologicalCompensation]⟩

@[legal_model] def excludedFundNatureMapping :
    LegalModel.EnumerationMapping excludedFundNatureBinding :=
  { entries := [("具有生态补偿性质", [.ecologicalCompensation])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第26条对不同性质政府性基金允许自主实施的减免缓征动作列表。 -/
@[legal_model] def permittedFundRelief (nature : FundNature) : List FundReliefAction :=
  match nature with
  | .general => [.reduce, .exempt, .defer]
  | .ecologicalCompensation => []

@[legal_model] def permittedFundReliefModel : LegalModel (FundNature → List FundReliefAction) :=
  ⟨{ source := srcArt26
     methods := [.literal]
     conclusion := "一般政府性基金可依发展需要自主减征、免征、缓征；具有生态补偿性质的政府性基金不得依本条自主减征、免征或缓征。"
     scopeNote := "本条为“可以”型授权，是否实际减免缓征仍取决于发展需要与具体决定。"
     externalFacts := ["待核定目标政府性基金是否具有生态补偿性质。"] },
   permittedFundRelief⟩

/-- 第26条生态补偿红线定理：具有生态补偿性质的政府性基金，不得依本条自主减征、免征或缓征。 -/
theorem ecological_fund_no_autonomous_relief (a : FundReliefAction) :
    a ∉ permittedFundRelief .ecologicalCompensation := by
  simp [permittedFundRelief]

/-- 第26条一般基金授权完备定理：非生态补偿性质的政府性基金涵盖全部三类自主调控动作。 -/
theorem general_fund_all_relief_permitted (a : FundReliefAction) :
    a ∈ permittedFundRelief .general := by
  cases a <;> simp [permittedFundRelief]

/-! ## 第28条第1—3款：全岛封关前后“一线”进口关税与离境出口关税 -/

@[legal_source] def srcArt28p1 : SourceText where
  provision := ⟨.registered "cn_05_062", "2021-06-10", 28, "1"⟩
  quotation := "全岛封关运作、简并税制后，海南自由贸易港对进口征税商品实行目录管理，目录之外的货物进入海南自由贸易港，免征进口关税。进口征税商品目录由国务院财政部门会同国务院有关部门和海南省制定。"

@[legal_source] def srcArt28p2 : SourceText where
  provision := ⟨.registered "cn_05_062", "2021-06-10", 28, "2"⟩
  quotation := "全岛封关运作、简并税制前，对部分进口商品，免征进口关税、进口环节增值税和消费税。"

@[legal_source] def srcArt28p3 : SourceText where
  provision := ⟨.registered "cn_05_062", "2021-06-10", 28, "3"⟩
  quotation := "对由海南自由贸易港离境的出口应税商品，征收出口关税。"

/-- 第28条与第29条共同使用的制度阶段划分：全岛封关运作、简并税制前与后。 -/
@[legal_model, legal_non_action] inductive ClosureStage where
  | beforeClosureAndSimplification
  | afterClosureAndSimplification
  deriving DecidableEq, Repr

/-- 第28条“一线”进出境税收处理结果。 -/
@[legal_model, legal_non_action] inductive FirstLineTaxTreatment where
  | exemptImportTariff
  | taxableUnderCatalog
  | preClosurePartialThreeTaxExempt
  | preClosureStandardImportTax
  | levyExportTariff
  | nonTaxableExport
  deriving DecidableEq, Repr

attribute [legal_auxiliary "全岛封关运作、简并税制前未纳入部分免税清单的进口商品常规征税状态"]
  FirstLineTaxTreatment.preClosureStandardImportTax
attribute [legal_auxiliary "非出口应税商品离境时不触发第28条第3款出口关税征收的状态"]
  FirstLineTaxTreatment.nonTaxableExport

@[legal_model] def closureStagesBinding : LegalModel (List ClosureStage) :=
  ⟨{ source := srcArt28p1
     methods := [.literal, .systematic]
     conclusion := "第28条以“全岛封关运作、简并税制”为界区分前后两阶段进口税收规则。"
     scopeNote := "全岛封关运作、简并税制的具体日期需由国务院及有关部门正式公告确定，模型不预设日期。"
     supporting := [⟨srcArt28p2, .relatedProvision, "第28条第2款规定封关运作、简并税制前的过渡免税规则。"⟩] },
   [.beforeClosureAndSimplification, .afterClosureAndSimplification]⟩

@[legal_model] def closureStagesMapping :
    LegalModel.EnumerationMapping closureStagesBinding :=
  { entries :=
      [("全岛封关运作、简并税制前", [.beforeClosureAndSimplification]),
       ("全岛封关运作、简并税制后", [.afterClosureAndSimplification])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def firstLineTaxTreatmentsBinding : LegalModel (List FirstLineTaxTreatment) :=
  ⟨{ source := srcArt28p1
     methods := [.literal, .systematic]
     conclusion := "第28条第1—3款明列封关后目录外免征进口关税、目录内进口征税商品、封关前部分商品免征三税及离境出口应税商品征收出口关税四类处理。"
     scopeNote := "封关后销售税简并规则见第27条；目录具体清单依第28条第1款后段制定。"
     supporting :=
       [⟨srcArt28p2, .relatedProvision, "第28条第2款明列封关前部分进口商品免征进口关税、进口环节增值税和消费税。"⟩,
        ⟨srcArt28p3, .relatedProvision, "第28条第3款明列离境出口应税商品征收出口关税。"⟩] },
   [.exemptImportTariff, .taxableUnderCatalog, .preClosurePartialThreeTaxExempt, .levyExportTariff]⟩

@[legal_model] def firstLineTaxTreatmentsMapping :
    LegalModel.EnumerationMapping firstLineTaxTreatmentsBinding :=
  { entries :=
      [("免征进口关税", [.exemptImportTariff]),
       ("进口征税商品", [.taxableUnderCatalog]),
       ("免征进口关税、进口环节增值税和消费税", [.preClosurePartialThreeTaxExempt]),
       ("征收出口关税", [.levyExportTariff])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第28条第1、2款“一线”进口税收判定。 -/
@[legal_model] def firstLineImportTax (stage : ClosureStage)
    (onImportTaxableCatalog : Bool) (onPreClosureExemptList : Bool) : FirstLineTaxTreatment :=
  match stage with
  | .afterClosureAndSimplification =>
    if onImportTaxableCatalog then .taxableUnderCatalog else .exemptImportTariff
  | .beforeClosureAndSimplification =>
    if onPreClosureExemptList then .preClosurePartialThreeTaxExempt else .preClosureStandardImportTax

@[legal_model] def firstLineImportTaxModel :
    LegalModel (ClosureStage → Bool → Bool → FirstLineTaxTreatment) :=
  ⟨{ source := srcArt28p1
     methods := [.literal, .systematic]
     conclusion := "封关简并税制后实行负面目录管理，目录外货物免征进口关税；封关简并税制前仅对部分清单内进口商品免征进口关税、进口环节增值税和消费税。"
     scopeNote := "仅判定第28条第1、2款规定的制度路径，不核定具体商品税则号列归类。"
     supporting := [⟨srcArt28p2, .relatedProvision, "第28条第2款规定封关前过渡期部分进口商品三税免征。"⟩]
     externalFacts := ["待核定当前是否已完成全岛封关运作、简并税制及商品清单归属。"] },
   firstLineImportTax⟩

/-- 第28条第3款由海南自由贸易港离境的出口关税判定。 -/
@[legal_model] def firstLineExportTax (isExportTaxableGood : Bool) : FirstLineTaxTreatment :=
  if isExportTaxableGood then .levyExportTariff else .nonTaxableExport

@[legal_model] def firstLineExportTaxModel : LegalModel (Bool → FirstLineTaxTreatment) :=
  ⟨{ source := srcArt28p3
     methods := [.literal]
     conclusion := "由海南自由贸易港离境的出口应税商品，征收出口关税。"
     scopeNote := "是否属于出口应税商品须依国家出口关税税率表及海关规则核定。"
     externalFacts := ["待核定离境货物是否属于出口应税商品。"] },
   firstLineExportTax⟩

/-- 第28条第1款全称定理：封关简并税制后，货物免征进口关税当且仅当不在进口征税商品目录内。 -/
theorem postClosure_outsideCatalog_exempt_iff (onCatalog preExempt : Bool) :
    firstLineImportTax .afterClosureAndSimplification onCatalog preExempt = .exemptImportTariff ↔
      onCatalog = false := by
  cases onCatalog <;> simp [firstLineImportTax]

/-- 第28条第2款全称定理：封关简并税制前，享受进口三税免征当且仅当属于部分免税进口商品范围。 -/
theorem preClosure_exempt_iff (onCatalog preExempt : Bool) :
    firstLineImportTax .beforeClosureAndSimplification onCatalog preExempt =
      .preClosurePartialThreeTaxExempt ↔ preExempt = true := by
  cases preExempt <;> simp [firstLineImportTax]

/-- 第28条第3款全称定理：离境货物征收出口关税当且仅当属于出口应税商品。 -/
theorem export_taxable_levies_tariff_iff (taxable : Bool) :
    firstLineExportTax taxable = .levyExportTariff ↔ taxable = true := by
  cases taxable <;> simp [firstLineExportTax]

/-! ## 第29条第1—3款：“二线”货物税收（加工增值免关税）、内地入港退税与离岛免税 -/

@[legal_source] def srcArt29p1 : SourceText where
  provision := ⟨.registered "cn_05_062", "2021-06-10", 29, "1"⟩
  quotation := "货物由海南自由贸易港进入内地，原则上按照进口征税；但是，对鼓励类产业企业生产的不含进口料件或者含进口料件在海南自由贸易港加工增值达到一定比例的货物，免征关税。具体办法由国务院有关部门会同海南省制定。"

@[legal_source] def srcArt29p2 : SourceText where
  provision := ⟨.registered "cn_05_062", "2021-06-10", 29, "2"⟩
  quotation := "货物由内地进入海南自由贸易港，按照国务院有关规定退还已征收的增值税、消费税。"

@[legal_source] def srcArt29p3 : SourceText where
  provision := ⟨.registered "cn_05_062", "2021-06-10", 29, "3"⟩
  quotation := "全岛封关运作、简并税制前，对离岛旅客购买免税物品并提货离岛的，按照有关规定免征进口关税、进口环节增值税和消费税。全岛封关运作、简并税制后，物品在海南自由贸易港和内地之间进出的税收管理办法，由国务院有关部门会同海南省制定。"

/-- 第29条第1、2款“二线”货物进出税收结果。 -/
@[legal_model, legal_non_action] inductive SecondLineGoodsTaxOutcome where
  | taxedAsImport
  | tariffExemptOnly
  | refundVatAndConsumptionTax
  deriving DecidableEq, Repr

/-- 第29条第3款离岛旅客免税物品的封关前后税收结果。 -/
@[legal_model, legal_non_action] inductive OffshoreDutyFreeOutcome where
  | exemptImportTariffVatConsumption
  | notQualifiedOffshoreDutyFree
  | governedByPostClosureMeasures
  deriving DecidableEq, Repr

attribute [legal_auxiliary "封关前不满足离岛旅客购买免税物品并提货离岛条件时的不适用状态"]
  OffshoreDutyFreeOutcome.notQualifiedOffshoreDutyFree

/-- 第29条第1款“二线”货物由自贸港进入内地的税收判定输入（金额单位均为人民币“分”）。 -/
@[legal_model] structure SecondLineGoodsTaxInput where
  /-- 是否由鼓励类产业企业生产。 -/
  producedByEncouragedEnterprise : Bool
  /-- 是否含进口料件。 -/
  containsImportedMaterials : Bool
  /-- 货物内销价格（单位：分）。 -/
  domesticSalePriceFen : Nat
  /-- 料件价格合计（含进口料件及应计入分母的境内采购料件，单位：分）。 -/
  materialCostFen : Nat
  /-- 法定或配套规范确定的加工增值比例门槛分子（如 30 表示 30%）。 -/
  thresholdNum : Nat
  /-- 加工增值比例门槛分母（如 100）。需计算比例时，分母为 0 则返回 `none`。 -/
  thresholdDen : Nat
  deriving DecidableEq, Repr

@[legal_model] def secondLineGoodsTaxOutcomesBinding :
    LegalModel (List SecondLineGoodsTaxOutcome) :=
  ⟨{ source := srcArt29p1
     methods := [.literal]
     conclusion := "第29条第1款区分原则上按照进口征税与符合但书条件时的“免征关税”（仅免关税，不自动免除进口环节增值税和消费税）。"
     scopeNote := "配套规范（财关税〔2025〕12号、海关总署公告2025年第158号）已明确免征进口关税、照章征收进口环节增值税和消费税。" },
   [.taxedAsImport, .tariffExemptOnly]⟩

@[legal_model] def secondLineGoodsTaxOutcomesMapping :
    LegalModel.EnumerationMapping secondLineGoodsTaxOutcomesBinding :=
  { entries :=
      [("原则上按照进口征税", [.taxedAsImport]),
       ("免征关税", [.tariffExemptOnly])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def mainlandToPortTaxOutcomeBinding :
    LegalModel (List SecondLineGoodsTaxOutcome) :=
  ⟨{ source := srcArt29p2
     methods := [.literal]
     conclusion := "第29条第2款规定货物由内地进入海南自由贸易港，按照国务院有关规定退还已征收的增值税、消费税。"
     scopeNote := "具体退税程序与适用货类依国务院有关规定执行。" },
   [.refundVatAndConsumptionTax]⟩

@[legal_model] def mainlandToPortTaxOutcomeMapping :
    LegalModel.EnumerationMapping mainlandToPortTaxOutcomeBinding :=
  { entries := [("退还已征收的增值税、消费税", [.refundVatAndConsumptionTax])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def offshoreDutyFreeOutcomesBinding :
    LegalModel (List OffshoreDutyFreeOutcome) :=
  ⟨{ source := srcArt29p3
     methods := [.literal]
     conclusion := "第29条第3款在封关前赋予符合条件的离岛免税物品三税免征，封关后则授权国务院有关部门会同海南省另行制定物品进出税收管理办法。"
     scopeNote := "封关后离岛免税政策如何衔接不在本法正文硬编码，须以配套办法核验。" },
   [.exemptImportTariffVatConsumption, .governedByPostClosureMeasures]⟩

@[legal_model] def offshoreDutyFreeOutcomesMapping :
    LegalModel.EnumerationMapping offshoreDutyFreeOutcomesBinding :=
  { entries :=
      [("免征进口关税、进口环节增值税和消费税", [.exemptImportTariffVatConsumption]),
       ("由国务院有关部门会同海南省制定", [.governedByPostClosureMeasures])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 料件总价或门槛分母为零时比例无定义，返回 `none`。否则以整数交叉相乘判断是否达标。 -/
@[legal_model] def meetsValueAddedRatio (salePriceFen materialCostFen thresholdNum thresholdDen : Nat) :
    Option Bool :=
  if materialCostFen = 0 ∨ thresholdDen = 0 then none
  else some (decide (materialCostFen ≤ salePriceFen ∧
    (salePriceFen - materialCostFen) * thresholdDen ≥ materialCostFen * thresholdNum))

/-- 第29条第1款货物由海南自由贸易港进入内地的税收判定（含 fail-closed 异常输入拦截）。
- 仅鼓励类产业企业生产的含进口料件货物需计算比例，料件总价或门槛分母为零时该分支返回 `none`。
- 当 `producedByEncouragedEnterprise = false` 时，即使满足加工增值条件亦不适用免征关税但书。 -/
@[legal_model] def secondLineGoodsTax (x : SecondLineGoodsTaxInput) :
    Option SecondLineGoodsTaxOutcome :=
  if !x.producedByEncouragedEnterprise then
    some .taxedAsImport
  else if !x.containsImportedMaterials then
    some .tariffExemptOnly
  else
    (meetsValueAddedRatio x.domesticSalePriceFen x.materialCostFen x.thresholdNum x.thresholdDen).map
      fun meets => if meets then .tariffExemptOnly else .taxedAsImport

@[legal_model] def secondLineGoodsTaxModel :
    LegalModel (SecondLineGoodsTaxInput → Option SecondLineGoodsTaxOutcome) :=
  ⟨{ source := srcArt29p1
     methods := [.literal]
     conclusion := "货物由自贸港进入内地，非鼓励类产业企业生产的按进口征税。鼓励类产业企业生产的不含进口料件货物免征关税；含进口料件的，料件总价或门槛分母为零时返回未定（none），否则加工增值达标免征关税，未达标按进口征税。"
     scopeNote := "法律原文未固定加工增值比例具体数值，模型将其参数化；仅判定关税免征，不自动免除进口环节增值税和消费税。"
     assumptions :=
       ["金额以人民币整数分（Nat）计，增值比例采用交叉相乘精确判定。",
        "先判断企业资格，仅鼓励类产业企业生产的含进口料件货物需核算比例。料件总价或门槛分母为零时无法核算，返回 none。"]
     externalFacts :=
       ["待核定生产企业是否属于海南自由贸易港鼓励类产业企业。",
        "待核定加工增值比例门槛（配套规范现行规定为30%）及具体内销价格、料件计价口径（含海南自产货物扣除规则）。"] },
   secondLineGoodsTax⟩

/-- 第29条第2款货物由内地进入海南自由贸易港的退税规则。 -/
@[legal_model] def mainlandToPortGoodsTax : SecondLineGoodsTaxOutcome :=
  .refundVatAndConsumptionTax

@[legal_model] def mainlandToPortGoodsTaxModel : LegalModel SecondLineGoodsTaxOutcome :=
  ⟨{ source := srcArt29p2
     methods := [.literal]
     conclusion := "货物由内地进入海南自由贸易港，按照国务院有关规定退还已征收的增值税、消费税。"
     scopeNote := "仅表达法定退税原则，具体退税条件与流程依国务院有关规定。" },
   mainlandToPortGoodsTax⟩

/-- 第29条第3款离岛旅客免税物品封关前后判定。 -/
@[legal_model] def offshoreDutyFreeTax (stage : ClosureStage)
    (isDepartingTraveler : Bool) (picksUpAndLeavesIsland : Bool) : OffshoreDutyFreeOutcome :=
  match stage with
  | .beforeClosureAndSimplification =>
    if isDepartingTraveler && picksUpAndLeavesIsland then
      .exemptImportTariffVatConsumption
    else
      .notQualifiedOffshoreDutyFree
  | .afterClosureAndSimplification =>
    .governedByPostClosureMeasures

@[legal_model] def offshoreDutyFreeTaxModel :
    LegalModel (ClosureStage → Bool → Bool → OffshoreDutyFreeOutcome) :=
  ⟨{ source := srcArt29p3
     methods := [.literal]
     conclusion := "封关简并税制前，离岛旅客购买免税物品并提货离岛的，按规定免征进口关税、进口环节增值税和消费税；封关简并税制后，改依国务院有关部门会同海南省制定的物品进出税收管理办法。"
     scopeNote := "封关后不直接套用封关前离岛免税规则，显性保留授权办法衔接边界。"
     externalFacts := ["待核定是否处于封关运作前阶段，以及旅客是否实际购买免税物品并提货离岛。"] },
   offshoreDutyFreeTax⟩

/-- 第29条第1款主体门槛定理：非鼓励类产业企业生产的货物，不论是否含进口料件或增值高低，均不得依本款但书免征关税。 -/
theorem nonEncouraged_never_tariffExempt (x : SecondLineGoodsTaxInput)
    (h : x.producedByEncouragedEnterprise = false) :
    secondLineGoodsTax x = some .taxedAsImport := by
  simp [secondLineGoodsTax, h]

/-- 第29条第1款不含进口料件定理：鼓励类产业企业生产的不含进口料件货物进入内地，直接免征关税。 -/
theorem encouraged_noImportedMaterials_tariffExempt (x : SecondLineGoodsTaxInput)
    (hEnt : x.producedByEncouragedEnterprise = true)
    (hNoImp : x.containsImportedMaterials = false) :
    secondLineGoodsTax x = some .tariffExemptOnly := by
  simp [secondLineGoodsTax, hEnt, hNoImp]

/-- 第29条第1款 fail-closed 定理：鼓励类企业含进口料件货物，当料件总价或门槛分母为 0 时必返回 `none`。 -/
theorem importedMaterials_zeroDenominator_none (x : SecondLineGoodsTaxInput)
    (hEnt : x.producedByEncouragedEnterprise = true)
    (hImp : x.containsImportedMaterials = true)
    (hZero : x.materialCostFen = 0 ∨ x.thresholdDen = 0) :
    secondLineGoodsTax x = none := by
  simp [secondLineGoodsTax, hEnt, hImp, meetsValueAddedRatio, hZero]

/-- 第29条第1款加工增值免关税充要定理（在鼓励类企业、含进口料件且分母非零域内）：
免征关税当且仅当内销价格不低于料件总价且精确交叉相乘满足 `(sale - cost) * den ≥ cost * num`。 -/
theorem importedMaterials_tariffExempt_iff (x : SecondLineGoodsTaxInput)
    (hEnt : x.producedByEncouragedEnterprise = true)
    (hImp : x.containsImportedMaterials = true)
    (hc : x.materialCostFen ≠ 0)
    (hd : x.thresholdDen ≠ 0) :
    secondLineGoodsTax x = some .tariffExemptOnly ↔
      x.materialCostFen ≤ x.domesticSalePriceFen ∧
        (x.domesticSalePriceFen - x.materialCostFen) * x.thresholdDen ≥
          x.materialCostFen * x.thresholdNum := by
  simp [secondLineGoodsTax, meetsValueAddedRatio, hEnt, hImp, hc, hd]

/-- 第29条第1款单调性定理：在满足免征关税门槛后，提高内销价格不会丧失免征关税资格。 -/
theorem valueAdded_monotone_salePrice (x : SecondLineGoodsTaxInput) (extraFen : Nat)
    (hExempt : secondLineGoodsTax x = some .tariffExemptOnly) :
    secondLineGoodsTax { x with domesticSalePriceFen := x.domesticSalePriceFen + extraFen } =
      some .tariffExemptOnly := by
  by_cases hEnt : x.producedByEncouragedEnterprise = true
  · by_cases hImp : x.containsImportedMaterials = true
    · by_cases hZero : x.materialCostFen = 0 ∨ x.thresholdDen = 0
      · exfalso
        have hNone := importedMaterials_zeroDenominator_none x hEnt hImp hZero
        rw [hNone] at hExempt
        cases hExempt
      · have hc : x.materialCostFen ≠ 0 := fun h => hZero (Or.inl h)
        have hd : x.thresholdDen ≠ 0 := fun h => hZero (Or.inr h)
        have hCond := (importedMaterials_tariffExempt_iff x hEnt hImp hc hd).mp hExempt
        have hCond' :
            x.materialCostFen ≤ x.domesticSalePriceFen + extraFen ∧
              (x.domesticSalePriceFen + extraFen - x.materialCostFen) * x.thresholdDen ≥
                x.materialCostFen * x.thresholdNum := by
          refine ⟨Nat.le_trans hCond.1 (Nat.le_add_right _ _), ?_⟩
          have hSub : x.domesticSalePriceFen - x.materialCostFen ≤
              x.domesticSalePriceFen + extraFen - x.materialCostFen := by omega
          exact Nat.le_trans hCond.2 (Nat.mul_le_mul_right _ hSub)
        exact (importedMaterials_tariffExempt_iff
          { x with domesticSalePriceFen := x.domesticSalePriceFen + extraFen }
          hEnt hImp hc hd).mpr hCond'
    · have hNoImp : x.containsImportedMaterials = false := by cases h : x.containsImportedMaterials <;> simp_all
      exact encouraged_noImportedMaterials_tariffExempt
        { x with domesticSalePriceFen := x.domesticSalePriceFen + extraFen } hEnt hNoImp
  · have hNotEnt : x.producedByEncouragedEnterprise = false := by cases h : x.producedByEncouragedEnterprise <;> simp_all
    rw [nonEncouraged_never_tariffExempt x hNotEnt] at hExempt
    cases hExempt

/-- 第29条第1款严格不等号分歧定理：当且仅当加工增值恰好等于门槛比例（如 30%）时，将“达到（≥）”改为“超过（>）”会逆转免关税结果。 -/
theorem exact_threshold_distinguishes_ge_from_gt
    (costFen num den : Nat) (hc : costFen ≠ 0) (hd : den ≠ 0)
    (saleFen : Nat) (hGe : costFen ≤ saleFen)
    (hExact : (saleFen - costFen) * den = costFen * num) :
    secondLineGoodsTax
      { producedByEncouragedEnterprise := true
        containsImportedMaterials := true
        domesticSalePriceFen := saleFen
        materialCostFen := costFen
        thresholdNum := num
        thresholdDen := den } = some .tariffExemptOnly ∧
    ¬ ((saleFen - costFen) * den > costFen * num) := by
  constructor
  · exact (importedMaterials_tariffExempt_iff
      { producedByEncouragedEnterprise := true
        containsImportedMaterials := true
        domesticSalePriceFen := saleFen
        materialCostFen := costFen
        thresholdNum := num
        thresholdDen := den } rfl rfl hc hd).mpr ⟨hGe, Nat.le_of_eq hExact.symm⟩
  · omega

/-- 第29条第1款：比例判定无定义当且仅当料件总价或门槛分母为零。 -/
theorem meetsValueAddedRatio_none_iff (sale cost num den : Nat) :
    meetsValueAddedRatio sale cost num den = none ↔ cost = 0 ∨ den = 0 := by
  unfold meetsValueAddedRatio
  split <;> simp_all

/-- 第29条第3款全称定理：封关前离岛免税成立当且仅当同时满足离岛旅客与提货离岛两要件；封关后一律转由配套办法调整。 -/
theorem offshoreDutyFree_stage_and_conditions (stage : ClosureStage) (t p : Bool) :
    (stage = .beforeClosureAndSimplification →
      (offshoreDutyFreeTax stage t p = .exemptImportTariffVatConsumption ↔ t = true ∧ p = true)) ∧
    (stage = .afterClosureAndSimplification →
      offshoreDutyFreeTax stage t p = .governedByPostClosureMeasures) := by
  constructor
  · intro h
    subst h
    cases t <;> cases p <;> simp [offshoreDutyFreeTax]
  · intro h
    subst h
    rfl

/-! ## 匿名回归样例（临界值、正例与反例） -/

-- 第13条：未入清单的货物/物品自由进出，列入禁限清单即受限
example : firstLineAccess .goods .notListed = .freeEntryExitUnderSupervision ∧
    firstLineAccess .articles .restrictedOrProhibited = .restrictedByList := by decide

-- 第14条：自贸港→内地三类对象分化，内地→自贸港统一国内流通
example : secondLineRegime .goods .portToMainland = .importProceduresInPrinciple ∧
    secondLineRegime .articles .portToMainland = .regulatedByRules ∧
    secondLineRegime .transportMeans .portToMainland = .simplifiedImportManagement ∧
    secondLineRegime .goods .mainlandToPort = .domesticCirculation := by decide

-- 第16条：两项排除均无时径予放行；仅需检验检疫或仅实行许可证件管理均阻断径予放行
example : entryClearanceDecision ⟨false, false⟩ = .directRelease ∧
    entryClearanceDecision ⟨true, false⟩ = .standardClearanceRequired ∧
    entryClearanceDecision ⟨false, true⟩ = .standardClearanceRequired := by decide

-- 第26条：一般政府性基金可自主减/免/缓征；生态补偿性质基金列表为空
example : permittedFundRelief .general = [.reduce, .exempt, .defer] ∧
    permittedFundRelief .ecologicalCompensation = [] := by decide

-- 第28条：封关后目录外免进口关税、目录内征税；封关前清单内三税免征；离境出口应税商品征出口关税
example : firstLineImportTax .afterClosureAndSimplification false false = .exemptImportTariff ∧
    firstLineImportTax .afterClosureAndSimplification true true = .taxableUnderCatalog ∧
    firstLineImportTax .beforeClosureAndSimplification false true = .preClosurePartialThreeTaxExempt ∧
    firstLineExportTax true = .levyExportTariff := by decide

-- 第29条第1款：对照配套规范 30% 门槛（100.00元料件 → 130.00元恰达30%免征关税；129.99元差1分按进口征税；非鼓励类企业130.00元仍按进口征税；鼓励类企业含进口料件且料件总价为0返回none）
example :
    let exact30 : SecondLineGoodsTaxInput :=
      { producedByEncouragedEnterprise := true
        containsImportedMaterials := true
        domesticSalePriceFen := 13000
        materialCostFen := 10000
        thresholdNum := 30
        thresholdDen := 100 }
    let shortByOneFen : SecondLineGoodsTaxInput := { exact30 with domesticSalePriceFen := 12999 }
    let nonEncouraged : SecondLineGoodsTaxInput := { exact30 with producedByEncouragedEnterprise := false }
    let zeroCost : SecondLineGoodsTaxInput := { exact30 with materialCostFen := 0 }
    secondLineGoodsTax exact30 = some .tariffExemptOnly ∧
    secondLineGoodsTax shortByOneFen = some .taxedAsImport ∧
    secondLineGoodsTax nonEncouraged = some .taxedAsImport ∧
    secondLineGoodsTax zeroCost = none := by decide

-- 零分母只阻断需要核算比例的分支。
example : meetsValueAddedRatio 1 0 30 100 = none := by decide
example : meetsValueAddedRatio 1 1 0 0 = none := by decide
example : secondLineGoodsTax ⟨true, true, 1, 0, 30, 100⟩ = none := by decide
example : secondLineGoodsTax ⟨false, true, 1, 0, 30, 100⟩ = some .taxedAsImport := by decide
example : secondLineGoodsTax ⟨true, false, 1, 0, 30, 100⟩ = some .tariffExemptOnly := by decide

-- 第29条第3款：封关前离岛旅客未提货离岛不免税；封关后转由配套办法调整
example : offshoreDutyFreeTax .beforeClosureAndSimplification true true = .exemptImportTariffVatConsumption ∧
    offshoreDutyFreeTax .beforeClosureAndSimplification true false = .notQualifiedOffshoreDutyFree ∧
    offshoreDutyFreeTax .afterClosureAndSimplification true true = .governedByPostClosureMeasures := by decide

end CnLaw.Semantics.Economic.HainanFreeTradePort.TradeAndCustomsTax
