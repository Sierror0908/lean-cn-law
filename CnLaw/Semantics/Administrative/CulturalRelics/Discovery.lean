import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Semantics.Administrative.FixedFines.Administrative

/-!
# 《中华人民共和国文物保护法》发现、拣选与追缴
2024年11月8日第二次修订，2025年3月1日起施行（第101条）。
文化和旅游部 https://zwgk.mct.gov.cn/zfxxgkml/zcfg/fl/202503/t20250311_958788.html

第46条区分疑似文物与文物，第76条区分留用资格与实际留用，
第91条区分追缴、警告与严重情形的罚款。事实待定不作否定处理。
-/
namespace CnLaw.Semantics.CulturalRelics.Discovery
open CnLaw CnLaw.Organization CnLaw.Semantics.FixedFine

@[legal_auxiliary "按三值析取汇总列表中各项的事实状态，空表以否定为单位元"]
private def anyStatus {α : Type} (items : List α) (status : α → FactStatus) : FactStatus :=
  items.foldr (fun item rest => (status item).or rest) .negated

/-! ## 第46条 -/

@[legal_source] def discoveryText : LawSource.SourceText where
  provision := ⟨.registered "cn_04_004", "2024-11-08", 46, "1"⟩
  quotation := "在建设工程、农业生产等活动中，任何单位或者个人发现文物或者疑似文物的，应当保护现场，立即报告当地文物行政部门；文物行政部门应当在接到报告后二十四小时内赶赴现场，并在七日内提出处理意见。文物行政部门应当采取措施保护现场，必要时可以通知公安机关或者海上执法机关协助；发现重要文物的，应当立即上报国务院文物行政部门，国务院文物行政部门应当在接到报告后十五日内提出处理意见。"

@[legal_source] def ownershipText : LawSource.SourceText where
  provision := ⟨.registered "cn_04_004", "2024-11-08", 46, "2"⟩
  quotation := "依照前款规定发现的文物属于国家所有，任何单位或者个人不得哄抢、私分、藏匿。"

/-- 文物、疑似文物任一类别均可触发保护和报告义务。 -/
@[legal_model, legal_non_action] inductive DiscoveryObject where
  | relic | suspected
  deriving DecidableEq

@[legal_model] def reportObjects : LegalModel (List DiscoveryObject) :=
  ⟨{ source := discoveryText, methods := [.literal]
     conclusion := "文物、疑似文物任一类别均可触发保护和报告义务。"
     scopeNote := "两项可重叠。第二款的国家所有和禁止行为仅针对文物。" },
    [.relic, .suspected]⟩

@[legal_model] def reportObjectsMapping : LegalModel.EnumerationMapping reportObjects where
  entries := [("文物", [.relic]),
    ("疑似文物", [.suspected])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 同一单位或个人在一次活动中发现的物品。分别返回保护现场并立即报告的义务、
国家所有与禁止哄抢、私分、藏匿的适用状态。 -/
@[legal_model] def discovery (inActivity relic suspected : FactStatus) : FactStatus × FactStatus :=
  let reportable := anyStatus reportObjects.expected fun
    | .relic => relic
    | .suspected => suspected
  (inActivity.and reportable, inActivity.and relic)

@[legal_model] def discoveryBinding : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := discoveryText, methods := [.literal, .systematic]
     supporting := [⟨ownershipText, .relatedProvision, "第二款承接第一款发现情形，客体只写文物。"⟩]
     conclusion := "疑似即须保护现场并立即报告当地文物行政部门。仅凭疑似不能确定第二款效果。"
     scopeNote := "只判断本条效果，不以已履行报告义务作为国家所有的条件。"
     assumptions := ["分别记录发现时的疑似情况和物品的文物属性，二者可并存。"]
     externalFacts := ["建设工程、农业生产等活动范围，发现物是否为文物、是否疑似。"] }, discovery⟩

theorem discovery_iff (a r s : FactStatus) :
    ((discovery a r s).1 = .established ↔ a = .established ∧
      (r = .established ∨ s = .established)) ∧
    ((discovery a r s).2 = .established ↔ a = .established ∧ r = .established) := by
  cases a <;> cases r <;> cases s <;> decide

/-- 接报后的三个独立时限检验，按赶赴现场、地方处理意见、国务院文物行政部门
处理意见排列。最后一项只在重要文物已上报并由该部门接报的场景查询。 -/
@[legal_model] def timely (elapsedSeconds localDay centralDay : Nat) : Bool × Bool × Bool :=
  (decide (elapsedSeconds ≤ 86400), decide (localDay ≤ 7), decide (centralDay ≤ 15))

@[legal_model] def timelyBinding : LegalModel (Nat → Nat → Nat → Bool × Bool × Bool) :=
  ⟨{ source := discoveryText, methods := [.literal]
     conclusion := "当地接报后二十四小时内赶赴现场，七日内提出处理意见。重要文物立即上报后，中央接报起十五日内提出处理意见。"
     scopeNote := "各分量单独查询。只核对已发生行为的时限，不计算起算日、顺延或判断立即上报。"
     assumptions := ["内含本数。精确整秒输入，不截去小数秒。日数按各自接报后的法定计数输入，不折算成小时。"]
     externalFacts := ["两个机关各自接报事实、重要文物认定、经过秒数及已核定的期间日数。"] }, timely⟩

theorem timely_iff (s l c : Nat) :
    ((timely s l c).1 = true ↔ s ≤ 24 * 60 * 60) ∧
    ((timely s l c).2.1 = true ↔ l ≤ 7) ∧
    ((timely s l c).2.2 = true ↔ c ≤ 15) := by simp [timely]

/-- 各期限的前一单位、端点与后一单位。 -/
example :
    timely 86399 6 14 = (true, true, true) ∧
    timely 86400 7 15 = (true, true, true) ∧
    timely 86401 8 16 = (false, false, false) := by decide

/-! ## 第76条 -/

@[legal_source] def sortingText : LawSource.SourceText where
  provision := ⟨.registered "cn_04_004", "2024-11-08", 76, "1"⟩
  quotation := "银行、冶炼厂、造纸厂以及废旧物资回收单位，应当与当地文物行政部门共同负责拣选掺杂在金银器和废旧物资中的文物。拣选文物除供银行研究所必需的历史货币可以由中国人民银行留用外，应当移交当地文物行政部门。移交拣选文物，应当给予合理补偿。"

/-- 四类单位中任一身份即可满足共同拣选的单位身份条件。 -/
@[legal_model, legal_non_action] inductive SortingParty where
  | bank | smelter | paperMill | recycler
  deriving DecidableEq

@[legal_model] def sortingParties : LegalModel (List SortingParty) :=
  ⟨{ source := sortingText, methods := [.literal]
     conclusion := "四类单位中任一身份即可满足共同拣选的单位身份条件。"
     scopeNote := "只列与当地文物行政部门共同负责的单位，不判断个案身份。" },
    [.bank, .smelter, .paperMill, .recycler]⟩

@[legal_model] def sortingPartiesMapping : LegalModel.EnumerationMapping sortingParties where
  entries := [("银行", [.bank]),
    ("冶炼厂", [.smelter]),
    ("造纸厂", [.paperMill]),
    ("废旧物资回收单位", [.recycler])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 银行、冶炼厂、造纸厂、废旧物资回收单位可有重叠身份。 -/
@[legal_model] def jointSorting (bank smelter paperMill recycler mixed : FactStatus) : FactStatus :=
  let listed := anyStatus sortingParties.expected fun
    | .bank => bank
    | .smelter => smelter
    | .paperMill => paperMill
    | .recycler => recycler
  listed.and mixed

@[legal_model] def sortingBinding : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := sortingText, methods := [.literal]
     conclusion := "任一列明主体对掺杂在金银器和废旧物资中的文物，与当地文物行政部门共同负责拣选。"
     scopeNote := "只核对第一句的共同拣选责任，不由身份推定已拣选或违法。"
     externalFacts := ["四类主体资格及文物掺杂事实。"] }, jointSorting⟩

theorem jointSorting_iff (b s p r m : FactStatus) :
    jointSorting b s p r m = .established ↔
      (b = .established ∨ s = .established ∨ p = .established ∨ r = .established) ∧
        m = .established := by
  cases b <;> cases s <;> cases p <;> cases r <;> cases m <;> decide

/-- 已拣选文物的处置。依次判断中国人民银行可否留用、是否仍须移交当地文物
行政部门、移交是否触发合理补偿。其他银行留用不能填作央行留用。 -/
@[legal_model] def disposition (historicCurrency neededForResearch retainedByPBC transferred :
    FactStatus) : FactStatus × FactStatus × FactStatus :=
  let eligible := historicCurrency.and neededForResearch
  (eligible, (eligible.and retainedByPBC).not, transferred)

@[legal_model] def dispositionBinding : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := sortingText, methods := [.literal]
     conclusion := "限供银行研究所必需的历史货币可由中国人民银行留用。按实际合法留用排除移交义务，移交触发合理补偿。"
     scopeNote := "已拣选文物的处置路径。移交义务表示应走移交路径，不表示尚未履行。不推算补偿金额。"
     assumptions := ["可以留用是选择权，具备资格但未行使时仍按一般路径移交。"]
     externalFacts := ["历史货币属性、银行研究必要性、中国人民银行实际留用、向当地文物行政部门移交。"] },
    disposition⟩

theorem disposition_iff (h n p t : FactStatus) :
    ((disposition h n p t).1 = .established ↔ h = .established ∧ n = .established) ∧
    ((disposition h n p t).2.1 = .negated ↔
      h = .established ∧ n = .established ∧ p = .established) ∧
    ((disposition h n p t).2.2 = .established ↔ t = .established) := by
  cases h <;> cases n <;> cases p <;> cases t <;> decide

/-- 留用资格、实际行使与研究必要性待定的区别。 -/
example :
    disposition .established .established .established .negated =
      (.established, .negated, .negated) ∧
    disposition .established .established .negated .established =
      (.established, .established, .established) ∧
    disposition .established .negated .established .negated =
      (.negated, .established, .negated) ∧
    disposition .established .undetermined .established .negated =
      (.undetermined, .undetermined, .negated) := by decide

/-! ## 第91条 -/

@[legal_source] def sanctionText : LawSource.SourceText where
  provision := ⟨.registered "cn_04_004", "2024-11-08", 91, "1"⟩
  quotation := "有下列行为之一的，由县级以上人民政府文物行政部门会同公安机关、海上执法机关追缴文物，给予警告；情节严重的，对单位处十万元以上三百万元以下的罚款，对个人处五千元以上五万元以下的罚款：\n（一）发现文物隐匿不报或者拒不上交；\n（二）未按照规定移交拣选文物。"

/-- 第一项的隐匿不报与拒不上交为两个选择分支，第二项独立成立。 -/
@[legal_model, legal_action] inductive Violation where
  | concealWithoutReport | refuseSurrender | transferBreach
  deriving DecidableEq

@[legal_model] def violations : LegalModel (List Violation) :=
  ⟨{ source := sanctionText, methods := [.literal]
     conclusion := "第一项的隐匿不报与拒不上交为两个选择分支，第二项独立成立。"
     scopeNote := "第一项两支均以发现文物为前提。第二项须另核移交违规事实。" },
    [.concealWithoutReport, .refuseSurrender, .transferBreach]⟩

@[legal_model] def violationsMapping : LegalModel.EnumerationMapping violations where
  entries := [("隐匿不报", [.concealWithoutReport]),
    ("拒不上交", [.refuseSurrender]),
    ("未按照规定移交拣选文物", [.transferBreach])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

@[legal_model] def violationActions : LegalModel (Violation → List Shared.ActionVocabulary.Action) :=
  ⟨{ source := sanctionText, methods := [.literal]
     conclusion := "按所涉义务提取报告、上交和移交的动作成分，后两者均涉及交付。"
     scopeNote := "只标识所涉动作。隐匿不报、拒绝或未按规定履行的区别由本条行为类型保留，不能据此认定已履行。" },
    fun
      | .concealWithoutReport => [.report]
      | .refuseSurrender | .transferBreach => [.submit]⟩

/-- 第一项的发现文物事实不限于第46条活动。第二项是否违反移交规定另核，
不能把尚未移交直接判为违法。依次为追缴并警告、罚款。 -/
@[legal_model] def consequences (foundRelic concealedWithoutReport refused transferBreach serious :
    FactStatus) : FactStatus × FactStatus :=
  let act := anyStatus violations.expected fun
    | .concealWithoutReport => foundRelic.and concealedWithoutReport
    | .refuseSurrender => foundRelic.and refused
    | .transferBreach => transferBreach
  (act, act.and serious)

@[legal_model] def consequencesBinding : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := sanctionText, methods := [.literal, .systematic]
     supporting := [⟨discoveryText, .relatedProvision, "报告义务也覆盖疑似文物，不能反推第一项成立。"⟩,
       ⟨sortingText, .relatedProvision, "核定第二项须考虑中国人民银行合法留用例外。"⟩]
     conclusion := "任一项成立，由县级以上人民政府文物行政部门会同公安机关、海上执法机关追缴文物，给予警告。严重才另处罚款。"
     scopeNote := "只判断第九十一条列举效果，不评价其他责任。"
     assumptions := ["第一项两种行为均以发现文物为前提。"]
     externalFacts := ["发现文物、隐匿不报、拒不上交、违反拣选文物移交规定及情节严重的认定。"] },
    consequences⟩

theorem consequences_iff (r h f b s : FactStatus) :
    let trigger := (r = .established ∧ (h = .established ∨ f = .established)) ∨ b = .established
    ((consequences r h f b s).1 = .established ↔ trigger) ∧
    ((consequences r h f b s).2 = .established ↔ trigger ∧ s = .established) := by
  cases r <;> cases h <;> cases f <;> cases b <;> cases s <;> decide

/-- 疑似、文物属性待定与情节严重待定分别检验。 -/
example :
    discovery .established .undetermined .established = (.established, .undetermined) ∧
    consequences .undetermined .established .negated .negated .established =
      (.undetermined, .undetermined) ∧
    consequences .negated .negated .negated .established .undetermined =
      (.established, .undetermined) ∧
    consequences .established .negated .established .negated .negated =
      (.established, .negated) := by decide

/-- 只考察拣选移交一项。即使已查明没有移交，依法留用时仍排除这一项。
未依法留用时还须核定不移交是否已构成违反规定，不能自行补设移交期限。 -/
@[legal_model] def sortingConsequences (historic needed retained noncompliance serious :
    FactStatus) : FactStatus × FactStatus :=
  let duty := (disposition historic needed retained .undetermined).2.1
  consequences .negated .negated .negated (duty.and noncompliance) serious

@[legal_model] def sortingConsequencesBinding : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := sanctionText, methods := [.literal, .systematic]
     supporting := [⟨sortingText, .relatedProvision, "第七十六条的移交路径限定第二项的义务范围。"⟩]
     conclusion := "仅在应走移交路径且未按规定履行时，第二项单独触发追缴和警告，情节严重另处罚款。"
     scopeNote := "孤立检验第二项，不排除第一项或其他责任。"
     assumptions := ["单独核对履行行为与规定的差异，不从未移交事实自动推出违法。"]
     externalFacts := ["历史货币、研究必要性、央行留用、履行情况是否不符合移交规定、严重程度。"] },
    sortingConsequences⟩

theorem sorting_fine_iff (h n p b s : FactStatus) :
    (sortingConsequences h n p b s).2 = .established ↔
      (h = .negated ∨ n = .negated ∨ p = .negated) ∧ b = .established ∧ s = .established := by
  cases h <;> cases n <;> cases p <;> cases b <;> cases s <;> decide

theorem lawful_retention_excludes_item_two (b s : FactStatus) :
    sortingConsequences .established .established .established b s = (.negated, .negated) := by
  cases b <;> cases s <;> decide

/-- 已核定行为与严重程度时，把两阶段判断接到 #1771 的分档验算。 -/
theorem fine_bridge (r h f b s unit : Bool) (fen : Nat) :
    accepts (RelicTransfer.route (r && h) (r && f) b s unit) fen = true ↔
      (consequences (.ofBool r) (.ofBool h) (.ofBool f) (.ofBool b) (.ofBool s)).2 =
        .established ∧
      ((unit = false ∧ 500000 ≤ fen ∧ fen ≤ 5000000) ∨
       (unit = true ∧ 10000000 ≤ fen ∧ fen ≤ 300000000)) := by
  rw [RelicTransfer.admissible_iff]
  cases r <;> cases h <;> cases f <;> cases b <;> cases s <;> simp [consequences, anyStatus, violations,
    FactStatus.ofBool, FactStatus.and, FactStatus.or]

/-! ## 逐条原文—规则机器核验投影（第 46、76、91 条） -/

/-- 本模块《文物保护法》发现、拣选与追缴各规范分句类别。 -/
@[legal_model, legal_non_action] inductive RelicDiscoveryNormClause where
  | art46p1ProtectAndReport
  | art46p1DepartmentResponseDeadlines
  | art46p1SceneProtectionAndAssist
  | art46p1ImportantRelicReportUp
  | art46p1StateCouncilOpinionDeadline
  | art46p2StateOwnershipNoHoarding
  | art76JointSortingDuty
  | art76TransferOrPbcRetention
  | art76ReasonableCompensation
  | art91RecoveryWarningAndFineIntro
  deriving DecidableEq, Repr

/-- 第 91 条两项违法行为列举。 -/
@[legal_model, legal_non_action] inductive Art91ViolationItem where
  | concealOrRefuseSurrender
  | failureToTransferSorted
  deriving DecidableEq, Repr

@[legal_model] def art46p1ReportClause : LegalModel (List RelicDiscoveryNormClause) :=
  (discoveryText.atPosition (.ordinary 46) "1"
    "在建设工程、农业生产等活动中，任何单位或者个人发现文物或者疑似文物的，应当保护现场，立即报告当地文物行政部门").literalModel
    "发现文物或者疑似文物的，应当保护现场并立即报告当地文物行政部门。"
    "仅核对第 46 条第 1 款第一分句的现场保护与立即报告义务。"
    [.art46p1ProtectAndReport]

@[legal_model] def art46p1ReportMapping : LegalModel.EnumerationMapping art46p1ReportClause :=
  art46p1ReportClause.mapSingleExplicit
    "在建设工程、农业生产等活动中，任何单位或者个人发现文物或者疑似文物的，应当保护现场，立即报告当地文物行政部门"
    [.art46p1ProtectAndReport]

@[norm_projection] def art46p1ReportProjection : LegalModel.EnumerationProjection art46p1ReportClause :=
  art46p1ReportMapping.statement .duty "任何单位或者个人"
    (decode := art46p1ReportMapping.decodeExact
      "保护现场，立即报告当地文物行政部门"
      "在建设工程、农业生产等活动中，任何单位或者个人发现文物或者疑似文物的，应当保护现场，立即报告当地文物行政部门")
    (prerequisites := ["在建设工程、农业生产等活动中发现文物或者疑似文物的"])

@[legal_model] def art46p1DeadlineClause : LegalModel (List RelicDiscoveryNormClause) :=
  (discoveryText.atPosition (.ordinary 46) "1"
    "文物行政部门应当在接到报告后二十四小时内赶赴现场，并在七日内提出处理意见。").literalModel
    "文物行政部门应当在接到报告后二十四小时内赶赴现场，并在七日内提出处理意见。"
    "仅核对第 46 条第 1 款第二分句的接报赶赴与七日处理意见程序。"
    [.art46p1DepartmentResponseDeadlines]

@[legal_model] def art46p1DeadlineMapping : LegalModel.EnumerationMapping art46p1DeadlineClause :=
  art46p1DeadlineClause.mapSingleExplicit "文物行政部门应当在接到报告后二十四小时内赶赴现场，并在七日内提出处理意见" [.art46p1DepartmentResponseDeadlines]

@[norm_projection] def art46p1DeadlineProjection : LegalModel.EnumerationProjection art46p1DeadlineClause :=
  art46p1DeadlineMapping.statement .procedure "文物行政部门"
    (decode := art46p1DeadlineMapping.decodeExact
      "在接到报告后二十四小时内赶赴现场，并在七日内提出处理意见"
      "文物行政部门应当在接到报告后二十四小时内赶赴现场，并在七日内提出处理意见")
    (proceduralTiming := some "接到报告后二十四小时内赶赴现场，七日内提出处理意见")

@[legal_model] def art46p1AssistClause : LegalModel (List RelicDiscoveryNormClause) :=
  (discoveryText.atPosition (.ordinary 46) "1"
    "文物行政部门应当采取措施保护现场，必要时可以通知公安机关或者海上执法机关协助").literalModel
    "文物行政部门应当采取措施保护现场，必要时可以通知公安机关或者海上执法机关协助。"
    "仅核对第 46 条第 1 款第三分句的保护现场与协助义务。"
    [.art46p1SceneProtectionAndAssist]

@[legal_model] def art46p1AssistMapping : LegalModel.EnumerationMapping art46p1AssistClause :=
  art46p1AssistClause.mapSingleExplicit "文物行政部门应当采取措施保护现场，必要时可以通知公安机关或者海上执法机关协助" [.art46p1SceneProtectionAndAssist]

@[norm_projection] def art46p1AssistProjection : LegalModel.EnumerationProjection art46p1AssistClause :=
  art46p1AssistMapping.statement .duty "文物行政部门"
    (decode := art46p1AssistMapping.decodeExact
      "采取措施保护现场，必要时可以通知公安机关或者海上执法机关协助"
      "文物行政部门应当采取措施保护现场，必要时可以通知公安机关或者海上执法机关协助")

@[legal_model] def art46p1ImportantClause : LegalModel (List RelicDiscoveryNormClause) :=
  (discoveryText.atPosition (.ordinary 46) "1"
    "发现重要文物的，应当立即上报国务院文物行政部门").literalModel
    "发现重要文物的，应当立即上报国务院文物行政部门。"
    "仅核对第 46 条第 1 款第四分句的重要文物立即上报程序。"
    [.art46p1ImportantRelicReportUp]

@[legal_model] def art46p1ImportantMapping : LegalModel.EnumerationMapping art46p1ImportantClause :=
  art46p1ImportantClause.mapSingleExplicit "发现重要文物的，应当立即上报国务院文物行政部门" [.art46p1ImportantRelicReportUp]

@[norm_projection] def art46p1ImportantProjection : LegalModel.EnumerationProjection art46p1ImportantClause :=
  art46p1ImportantMapping.statement .procedure "文物行政部门"
    (decode := art46p1ImportantMapping.decodeExact
      "发现重要文物的，应当立即上报国务院文物行政部门"
      "发现重要文物的，应当立即上报国务院文物行政部门")
    (prerequisites := ["发现重要文物的"])

@[legal_model] def art46p1CentralClause : LegalModel (List RelicDiscoveryNormClause) :=
  (discoveryText.atPosition (.ordinary 46) "1"
    "国务院文物行政部门应当在接到报告后十五日内提出处理意见。").literalModel
    "国务院文物行政部门应当在接到报告后十五日内提出处理意见。"
    "仅核对第 46 条第 1 款第五分句的十五日处理意见程序。"
    [.art46p1StateCouncilOpinionDeadline]

@[legal_model] def art46p1CentralMapping : LegalModel.EnumerationMapping art46p1CentralClause :=
  art46p1CentralClause.mapSingleExplicit "国务院文物行政部门应当在接到报告后十五日内提出处理意见" [.art46p1StateCouncilOpinionDeadline]

@[norm_projection] def art46p1CentralProjection : LegalModel.EnumerationProjection art46p1CentralClause :=
  art46p1CentralMapping.statement .procedure "国务院文物行政部门"
    (decode := art46p1CentralMapping.decodeExact
      "在接到报告后十五日内提出处理意见"
      "国务院文物行政部门应当在接到报告后十五日内提出处理意见")
    (proceduralTiming := some "接到报告后十五日内")

@[legal_model] def art46p2Clause : LegalModel (List RelicDiscoveryNormClause) :=
  ownershipText.literalModel
    "依照前款规定发现的文物属于国家所有，任何单位或者个人不得哄抢、私分、藏匿。"
    "仅核对第 46 条第 2 款的国有归属与禁止哄抢私分藏匿规范。"
    [.art46p2StateOwnershipNoHoarding]

@[legal_model] def art46p2Mapping : LegalModel.EnumerationMapping art46p2Clause :=
  art46p2Clause.mapSingleExplicit "依照前款规定发现的文物属于国家所有，任何单位或者个人不得哄抢、私分、藏匿" [.art46p2StateOwnershipNoHoarding]

@[norm_projection] def art46p2Projection : LegalModel.EnumerationProjection art46p2Clause :=
  art46p2Mapping.statement .prohibition "任何单位或者个人"
    (decode := art46p2Mapping.decodeExact
      "不得哄抢、私分、藏匿依照前款规定发现的文物"
      "依照前款规定发现的文物属于国家所有，任何单位或者个人不得哄抢、私分、藏匿")
    (prerequisites := ["依照前款规定发现的文物属于国家所有"])

@[legal_model] def art76JointClause : LegalModel (List RelicDiscoveryNormClause) :=
  (sortingText.atPosition (.ordinary 76) "1"
    "银行、冶炼厂、造纸厂以及废旧物资回收单位，应当与当地文物行政部门共同负责拣选掺杂在金银器和废旧物资中的文物。").literalModel
    "银行、冶炼厂、造纸厂以及废旧物资回收单位应当与当地文物行政部门共同负责拣选掺杂文物。"
    "仅核对第 76 条第 1 款第一句的共同拣选义务。"
    [.art76JointSortingDuty]

@[legal_model] def art76JointMapping : LegalModel.EnumerationMapping art76JointClause :=
  art76JointClause.mapSingleExplicit
    "银行、冶炼厂、造纸厂以及废旧物资回收单位，应当与当地文物行政部门共同负责拣选掺杂在金银器和废旧物资中的文物"
    [.art76JointSortingDuty]

@[norm_projection] def art76JointProjection : LegalModel.EnumerationProjection art76JointClause :=
  art76JointMapping.statement .duty "银行、冶炼厂、造纸厂以及废旧物资回收单位"
    (decode := art76JointMapping.decodeExact
      "应当与当地文物行政部门共同负责拣选掺杂在金银器和废旧物资中的文物"
      "银行、冶炼厂、造纸厂以及废旧物资回收单位，应当与当地文物行政部门共同负责拣选掺杂在金银器和废旧物资中的文物")

@[legal_model] def art76TransferClause : LegalModel (List RelicDiscoveryNormClause) :=
  (sortingText.atPosition (.ordinary 76) "1"
    "拣选文物除供银行研究所必需的历史货币可以由中国人民银行留用外，应当移交当地文物行政部门。").literalModel
    "拣选文物除供银行研究所必需的历史货币可以由中国人民银行留用外，应当移交当地文物行政部门。"
    "仅核对第 76 条第 1 款第二句的拣选文物移交义务与央行留用例外。"
    [.art76TransferOrPbcRetention]

@[legal_model] def art76TransferMapping : LegalModel.EnumerationMapping art76TransferClause :=
  art76TransferClause.mapSingleExplicit
    "拣选文物除供银行研究所必需的历史货币可以由中国人民银行留用外，应当移交当地文物行政部门"
    [.art76TransferOrPbcRetention]

@[norm_projection] def art76TransferProjection : LegalModel.EnumerationProjection art76TransferClause :=
  art76TransferMapping.statement .duty "银行、冶炼厂、造纸厂以及废旧物资回收单位"
    (decode := art76TransferMapping.decodeExact
      "应当将拣选文物移交当地文物行政部门"
      "拣选文物除供银行研究所必需的历史货币可以由中国人民银行留用外，应当移交当地文物行政部门")
    (exceptions := ["供银行研究所必需的历史货币可以由中国人民银行留用"])

@[legal_model] def art76CompClause : LegalModel (List RelicDiscoveryNormClause) :=
  (sortingText.atPosition (.ordinary 76) "1" "移交拣选文物，应当给予合理补偿。").literalModel
    "移交拣选文物，应当给予合理补偿。"
    "仅核对第 76 条第 1 款第三句的合理补偿义务。"
    [.art76ReasonableCompensation]

@[legal_model] def art76CompMapping : LegalModel.EnumerationMapping art76CompClause :=
  art76CompClause.mapSingleExplicit "移交拣选文物，应当给予合理补偿" [.art76ReasonableCompensation]

@[norm_projection] def art76CompProjection : LegalModel.EnumerationProjection art76CompClause :=
  art76CompMapping.statement .duty "移交拣选文物的单位"
    (decode := art76CompMapping.decodeExact "应当给予合理补偿" "移交拣选文物，应当给予合理补偿")
    (prerequisites := ["移交拣选文物"])

@[legal_model] def art91IntroClause : LegalModel (List RelicDiscoveryNormClause) :=
  (sanctionText.atPosition (.ordinary 91) "1"
    "有下列行为之一的，由县级以上人民政府文物行政部门会同公安机关、海上执法机关追缴文物，给予警告；情节严重的，对单位处十万元以上三百万元以下的罚款，对个人处五千元以上五万元以下的罚款：").literalModel
    "有法定两项行为之一的，追缴文物、给予警告；情节严重的，对单位或个人并处法定幅度罚款。"
    "仅核对第 91 条第 1 款的罚则统领句。"
    [.art91RecoveryWarningAndFineIntro]

@[legal_model] def art91IntroMapping : LegalModel.EnumerationMapping art91IntroClause :=
  art91IntroClause.mapSingleExplicit
    "有下列行为之一的，由县级以上人民政府文物行政部门会同公安机关、海上执法机关追缴文物，给予警告；情节严重的，对单位处十万元以上三百万元以下的罚款，对个人处五千元以上五万元以下的罚款："
    [.art91RecoveryWarningAndFineIntro]

@[norm_projection] def art91IntroProjection : LegalModel.EnumerationProjection art91IntroClause :=
  art91IntroMapping.statement .penalty "县级以上人民政府文物行政部门会同公安机关、海上执法机关"
    (decode := art91IntroMapping.decodeExact
      "对有下列行为之一的，追缴文物、给予警告；情节严重的并处罚款"
      "有下列行为之一的，由县级以上人民政府文物行政部门会同公安机关、海上执法机关追缴文物，给予警告；情节严重的，对单位处十万元以上三百万元以下的罚款，对个人处五千元以上五万元以下的罚款：")
    (prerequisites := ["有本条所列行为之一"])
    (quantityConstraint := some "情节严重的，对单位处十万元以上三百万元以下的罚款，对个人处五千元以上五万元以下的罚款")

@[legal_model] def art91Items : LegalModel (List Art91ViolationItem) :=
  (sanctionText.atPosition (.ordinary 91) "1"
    "（一）发现文物隐匿不报或者拒不上交；\n（二）未按照规定移交拣选文物。").literalModel
    "第 91 条列举的两项违法情形。"
    "逐项覆盖第 91 条第 1 款两项列举原文。"
    [.concealOrRefuseSurrender, .failureToTransferSorted]

@[legal_model] def art91ItemsMapping : LegalModel.EnumerationMapping art91Items :=
  art91Items.mapAtoms
    [("发现文物隐匿不报或者拒不上交", .concealOrRefuseSurrender),
     ("未按照规定移交拣选文物", .failureToTransferSorted)]

end CnLaw.Semantics.CulturalRelics.Discovery
