import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 中华人民共和国网络安全法（2025年修正版，2026年1月1日起施行）

全国目录编号 `cn_05_048`（经济法部门）。2016年11月7日第十二届全国人民代表大会常务委员会第二十四次会议通过；
根据2025年10月28日第十四届全国人民代表大会常务委员会第十八次会议《关于修改〈中华人民共和国网络安全法〉的决定》
（中华人民共和国主席令第六十一号）修正，自2026年1月1日起施行。
官方法源全文：国家互联网信息办公室 https://www.cac.gov.cn/2025-12/29/c_1768735112911946.htm
（与仓库固定镜像 `lexifina/china-law@8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f` 逐字核对一致）。

## 已建模条款与阅读导航
1. **第79条、第80条（适用边界）**：区分一般网络、涉密网络（叠加适用保密法律法规，不豁免本法）与军事网络（由中央军事委员会另行规定）。
2. **第25条（设备与专用产品准入）**：目录内网络关键设备和网络安全专用产品须经具备资格的机构安全认证合格或者安全检测符合要求，任一路径通过即可销售或者提供。
3. **第63条（违反第25条的罚则与10万元分档）**：先核验“法律、行政法规另有规定的，依照其规定”但书；基本措施、情节严重附加措施，以及违法所得不足10万元（定额2万—10万元）与10万元以上（1倍—5倍）的精确整数分（`Nat`）分档及临界跳跃。
4. **第37条、第67条（关基采购国家安全审查与使用罚则）**：区分第37条“采购”阶段审查义务与第67条“使用”阶段处罚要件的落差，建模采购金额1倍—10倍罚款与直接负责人员1万—10万元罚款，并如实证出零元采购金额时单位罚款退化为0分而个人罚款仍存续的边界。
5. **第73条（从轻、减轻或不予处罚转致）**：2025年修法新增，具有《中华人民共和国行政处罚法》规定情形时依法转致适用。

## 共用计算口径与模型边界
- 金额一律采用非负整数“分”（`Nat`）：1万元 = `1_000_000` 分，2万元 = `2_000_000` 分，10万元 = `10_000_000` 分，50万元 = `50_000_000` 分。
- 事实条件与外部认定统一采用强 Kleene 三值逻辑 `CnLaw.Organization.FactStatus`（`established` / `negated` / `undetermined`），未查明事实绝不静默塌缩为肯定或否定。
- 本模块不替代个案中目录归属、强制性国家标准符合性、国家安全影响评估、“情节严重”裁量、具体执法机关管辖及《行政处罚法》法定减轻幅度的外部认定。
-/

namespace CnLaw.Semantics.Cybersecurity.SupplyChainReview

open CnLaw CnLaw.Organization
open CnLaw.Semantics.Shared.ActionVocabulary

/-! ## 通用金额区间表示（单位：人民币分） -/

/-- 闭区间法定罚款幅度（单位：人民币分 `Nat`），两端均含本数（“以上”“以下”按行政处罚通行口径含本数）。 -/
@[legal_model] structure FineBand where
  minFen : Nat
  maxFen : Nat
  deriving DecidableEq, Repr

/-- 判断给定罚款金额（分）是否落入法定闭区间 `[minFen, maxFen]`。 -/
@[legal_model] def FineBand.contains (b : FineBand) (fineFen : Nat) : Bool :=
  decide (b.minFen ≤ fineFen) && decide (fineFen ≤ b.maxFen)

/-! ## 一、适用范围：涉密网络叠加适用与军事网络排除（第79条、第80条） -/

@[legal_source] def art79Source : LawSource.SourceText where
  provision := ⟨.registered "cn_05_048", "2025-10-28", 79, "1"⟩
  quotation := "存储、处理涉及国家秘密信息的网络的运行安全保护，除应当遵守本法外，还应当遵守保密法律、行政法规的规定。"

@[legal_source] def art80Source : LawSource.SourceText where
  provision := ⟨.registered "cn_05_048", "2025-10-28", 80, "1"⟩
  quotation := "军事网络的安全保护，由中央军事委员会另行规定。"

/-- 第79条、第80条区分的特殊网络类别，以及未落入该两条的一般网络与未核定状态。 -/
@[legal_model, legal_non_action] inductive NetworkCategory where
  /-- 存储、处理涉及国家秘密信息的网络（第79条） -/
  | stateSecret
  /-- 军事网络（第80条） -/
  | military
  /-- 非涉密、非军事的一般网络 -/
  | general
  /-- 网络类别尚未核定 -/
  | unresolved
  deriving DecidableEq, Repr

attribute [legal_auxiliary "不属于第79条、第80条明列特殊类别的一般网络，用于刻画本法通常适用情形"]
  NetworkCategory.general
attribute [legal_auxiliary "网络类别尚未核定的认识状态，不默认归入一般网络或军事网络"]
  NetworkCategory.unresolved

/-- 第79条、第80条明列的两种特殊网络类别。 -/
@[legal_model] def specialNetworkCategories : LegalModel (List NetworkCategory) :=
  ⟨{ source := art79Source
     methods := [.literal, .systematic]
     supporting := [⟨art80Source, .relatedProvision, "第80条明列军事网络的安全保护另行规定。"⟩]
     conclusion := "第79条明列涉密信息网络，第80条明列军事网络。"
     scopeNote := "仅枚举附则明列的两种特殊网络类别；具体网络是否涉密或属军事网络须外部核定。" },
   [.stateSecret, .military]⟩

@[legal_model] def specialNetworkCategoryMapping :
    LegalModel.EnumerationMapping specialNetworkCategories :=
  { entries :=
      [("存储、处理涉及国家秘密信息的网络", [.stateSecret]),
       ("军事网络", [.military])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 网络是否落入本法运行安全保护的适用范围：一般网络与涉密网络均须遵守本法，军事网络另行规定。 -/
@[legal_model] def subjectToCybersecurityLaw : NetworkCategory → FactStatus
  | .general => .established
  | .stateSecret => .established
  | .military => .negated
  | .unresolved => .undetermined

/-- 网络是否因第79条叠加适用保密法律、行政法规。军事网络由中央军委另行规定，本法不直接判定其保密法叠加关系。 -/
@[legal_model] def requiresSecrecyLawToo : NetworkCategory → FactStatus
  | .stateSecret => .established
  | .general => .negated
  | .military => .undetermined
  | .unresolved => .undetermined

@[legal_model] def scopeModel : LegalModel (NetworkCategory → FactStatus) :=
  ⟨{ source := art79Source
     methods := [.literal, .systematic]
     supporting := [⟨art80Source, .relatedProvision, "第80条将军事网络的安全保护交由中央军事委员会另行规定。"⟩]
     conclusion := "涉密网络除遵守本法外还须遵守保密法律法规（叠加而非豁免）；军事网络不适用本法一般安全保护规则。"
     scopeNote := "仅判断网络类别与本法适用入口的关系，不涉及其他法律的独立管辖。"
     externalFacts := ["目标网络是否属于存储、处理国家秘密信息的网络或军事网络。"] },
   subjectToCybersecurityLaw⟩

@[legal_model] def secrecyCumulativeModel : LegalModel (NetworkCategory → FactStatus) :=
  ⟨{ source := art79Source
     methods := [.literal]
     supporting := [⟨art80Source, .relatedProvision, "军事网络由中央军委另行规定，不在此处推定是否叠加一般保密法规。"⟩]
     conclusion := "存储、处理涉及国家秘密信息的网络在遵守本法的同时叠加遵守保密法律、行政法规。"
     scopeNote := "不替代《保守国家秘密法》及其实施条例下的具体定密与监管判断。"
     externalFacts := ["网络是否存储、处理涉及国家秘密的信息。"] },
   requiresSecrecyLawToo⟩

/-- 适用范围充要条件：一般网络与涉密网络均受本法调整，军事网络排除，未核定保持未定。 -/
theorem scope_iff (c : NetworkCategory) :
    scopeModel.expected c = .established ↔ c = .general ∨ c = .stateSecret := by
  cases c <;> decide

/-- 第79条叠加性质：涉密网络既受本法约束，又须叠加遵守保密法律、行政法规。 -/
theorem stateSecret_cumulative :
    scopeModel.expected .stateSecret = .established ∧
      secrecyCumulativeModel.expected .stateSecret = .established := by
  decide

/-- 第80条排除性质：军事网络不适用本法一般安全保护规则。 -/
theorem military_excluded :
    scopeModel.expected .military = .negated := by
  decide

/-! ## 二、网络关键设备和网络安全专用产品准入（第25条） -/

@[legal_source] def art25Source : LawSource.SourceText where
  provision := ⟨.registered "cn_05_048", "2025-10-28", 25, "1"⟩
  quotation := "网络关键设备和网络安全专用产品应当按照相关国家标准的强制性要求，由具备资格的机构安全认证合格或者安全检测符合要求后，方可销售或者提供。国家网信部门会同国务院有关部门制定、公布网络关键设备和网络安全专用产品目录，并推动安全认证和安全检测结果互认，避免重复认证、检测。"

/-- 第25条明列的两类目录内产品。 -/
@[legal_model, legal_non_action] inductive ListedProductKind where
  /-- 网络关键设备 -/
  | criticalEquipment
  /-- 网络安全专用产品 -/
  | specializedSecurityProduct
  deriving DecidableEq, Repr

@[legal_model] def listedProductKinds : LegalModel (List ListedProductKind) :=
  ⟨{ source := art25Source
     methods := [.literal]
     conclusion := "第25条规制对象为列入目录的网络关键设备和网络安全专用产品。"
     scopeNote := "具体产品是否列入现行《网络关键设备和网络安全专用产品目录》须由外部核定。" },
   [.criticalEquipment, .specializedSecurityProduct]⟩

@[legal_model] def listedProductKindMapping :
    LegalModel.EnumerationMapping listedProductKinds :=
  { entries :=
      [("网络关键设备", [.criticalEquipment]),
       ("网络安全专用产品", [.specializedSecurityProduct])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第25条明列的两种择一合规准入路径。 -/
@[legal_model, legal_non_action] inductive ClearancePath where
  /-- 安全认证合格 -/
  | securityCertification
  /-- 安全检测符合要求 -/
  | securityInspection
  deriving DecidableEq, Repr

@[legal_model] def listedClearancePaths : LegalModel (List ClearancePath) :=
  ⟨{ source := art25Source
     methods := [.literal]
     conclusion := "按相关国家标准强制性要求，由具备资格的机构安全认证合格与安全检测符合要求为并列择一准入路径。"
     scopeNote := "不包含检测认证机构资质审查和具体国标技术条款的内部核验。" },
   [.securityCertification, .securityInspection]⟩

@[legal_model] def clearancePathMapping :
    LegalModel.EnumerationMapping listedClearancePaths :=
  { entries :=
      [("安全认证合格", [.securityCertification]),
       ("安全检测符合要求", [.securityInspection])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第25条准入条件是否满足：对目录内产品，安全认证合格与安全检测符合要求满足其一即可（择一关系，避免重复认证、检测）。
`certifiedQualified` 与 `inspectedCompliant` 均以“按照相关国家标准的强制性要求、由具备资格的机构作出”为外部认定前提。 -/
@[legal_model] def art25ClearanceMet (certifiedQualified inspectedCompliant : FactStatus) : FactStatus :=
  certifiedQualified.or inspectedCompliant

/-- 第25条销售或提供许可判断：确认属于目录内某类产品时，取决于是否已满足至少一项准入路径。
非目录内产品不落入第25条强制认证检测限制，返回 `negated` 表示不适用本条前置准入义务（此处建模的是“已满足第25条准入方可销售/提供”）。 -/
@[legal_model] def art25SupplyCleared (kind : ListedProductKind) (inCatalogue certifiedQualified inspectedCompliant : FactStatus) : FactStatus :=
  let _ := kind
  inCatalogue.and (art25ClearanceMet certifiedQualified inspectedCompliant)

@[legal_model] def art25ClearanceModel : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art25Source
     methods := [.literal]
     conclusion := "“安全认证合格或者安全检测符合要求”为析取条件，且后句明确“推动安全认证和安全检测结果互认，避免重复认证、检测”，故择一成立即满足准入条件。"
     scopeNote := "仅判定第25条准入条件满足状态；认证/检测是否符合相关强制性国家标准及机构是否具备资格由外部核定。"
     externalFacts :=
       ["是否按照相关国家标准的强制性要求由具备资格的机构完成安全认证合格",
        "是否按照相关国家标准的强制性要求由具备资格的机构完成安全检测符合要求"] },
   art25ClearanceMet⟩

@[legal_model] def art25SupplyClearedModel :
    LegalModel (ListedProductKind → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art25Source
     methods := [.literal]
     conclusion := "属于目录内网络关键设备或网络安全专用产品且满足任一准入路径时，达到第25条规定的销售或提供前提。"
     scopeNote := "不替代其他法律法规（如《密码法》第26条关于商用密码产品检测认证的衔接规定）的并行要求。"
     externalFacts := ["产品归类及是否列入现行目录", "认证合格与检测符合要求的核验结果"] },
   art25SupplyCleared⟩

/-- 第25条择一准入充要条件：安全认证合格或安全检测符合要求任一成立即满足，无需重复通过两项。 -/
theorem art25_clearance_iff (cert insp : FactStatus) :
    art25ClearanceModel.expected cert insp = .established ↔
      cert = .established ∨ insp = .established := by
  cases cert <;> cases insp <;> decide

/-- 第25条互认与强 Kleene 性质：一项已确认为合格时，另一项即便未核查或未实施，准入仍已成立。 -/
theorem art25_single_path_suffices (other : FactStatus) :
    art25ClearanceModel.expected .established other = .established ∧
      art25ClearanceModel.expected other .established = .established := by
  cases other <;> decide

/-- 第25条目录内产品准入充要条件：确认属于目录内两类产品之一，且满足安全认证合格或安全检测符合要求中至少一项。 -/
theorem art25_supplyCleared_iff (kind : ListedProductKind) (inCat cert insp : FactStatus) :
    art25SupplyClearedModel.expected kind inCat cert insp = .established ↔
      inCat = .established ∧ (cert = .established ∨ insp = .established) := by
  cases kind <;> cases inCat <;> cases cert <;> cases insp <;> decide

/-! ## 三、违反第25条的法律责任与违法所得10万元分档（第63条） -/

@[legal_source] def art63Source : LawSource.SourceText where
  provision := ⟨.registered "cn_05_048", "2025-10-28", 63, "1"⟩
  quotation := "违反本法第二十五条规定，销售或者提供未经安全认证、安全检测或者安全认证不合格、安全检测不符合要求的网络关键设备和网络安全专用产品的，由有关主管部门责令停止销售或者提供，给予警告，没收违法所得；没有违法所得或者违法所得不足十万元的，并处二万元以上十万元以下罚款；违法所得十万元以上的，并处违法所得一倍以上五倍以下罚款；情节严重的，并可以责令暂停相关业务、停业整顿、吊销相关业务许可证或者吊销营业执照。法律、行政法规另有规定的，依照其规定。"

/-- 第63条明列的行政处罚与处置措施（前3项为基本必处措施，后4项为情节严重时的可选附加措施）。 -/
@[legal_model, legal_action] inductive Art63Measure where
  /-- 责令停止销售或者提供 -/
  | orderStopSupply
  /-- 给予警告 -/
  | warn
  /-- 没收违法所得 -/
  | confiscateProceeds
  /-- 责令暂停相关业务（情节严重可选） -/
  | suspendBusiness
  /-- 停业整顿（情节严重可选） -/
  | rectifyByClosure
  /-- 吊销相关业务许可证（情节严重可选） -/
  | revokeBusinessPermit
  /-- 吊销营业执照（情节严重可选） -/
  | revokeBusinessLicense
  deriving DecidableEq, Repr

@[legal_model] def art63ListedMeasures : LegalModel (List Art63Measure) :=
  ⟨{ source := art63Source
     methods := [.literal]
     conclusion := "第63条列举3项基本措施及情节严重时4项可选附加措施。"
     scopeNote := "罚款数额由独立罚款区间模型表达；具体执法管辖及“情节严重”认定由外部核定。" },
   [.orderStopSupply, .warn, .confiscateProceeds,
    .suspendBusiness, .rectifyByClosure, .revokeBusinessPermit, .revokeBusinessLicense]⟩

@[legal_model] def art63MeasureMapping :
    LegalModel.EnumerationMapping art63ListedMeasures :=
  { entries :=
      [("责令停止销售或者提供", [.orderStopSupply]),
       ("给予警告", [.warn]),
       ("没收违法所得", [.confiscateProceeds]),
       ("责令暂停相关业务", [.suspendBusiness]),
       ("停业整顿", [.rectifyByClosure]),
       ("吊销相关业务许可证", [.revokeBusinessPermit]),
       ("吊销营业执照", [.revokeBusinessLicense])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第63条动作枚举到跨专题共享动作词汇的本条解释适配。 -/
@[legal_model] def art63ActionConcepts :
    LegalModel (Art63Measure → List Action) :=
  ⟨art63ListedMeasures.reading,
   fun
     | .orderStopSupply => [.takeMeasure]
     | .warn => [.discipline]
     | .confiscateProceeds => [.takeMeasure]
     | .suspendBusiness => [.takeMeasure]
     | .rectifyByClosure => [.takeMeasure]
     | .revokeBusinessPermit => [.revoke]
     | .revokeBusinessLicense => [.revoke]⟩

/-- 第63条违法所得切档阈值：十万元 = `10_000_000` 分。 -/
@[legal_model] def art63ProceedsThresholdFen : Nat := 10_000_000

/-- 第63条定额档下限：二万元 = `2_000_000` 分。 -/
@[legal_model] def art63FixedMinFen : Nat := 2_000_000

/-- 第63条定额档上限：十万元 = `10_000_000` 分。 -/
@[legal_model] def art63FixedMaxFen : Nat := 10_000_000

/-- 第63条适用前提：属于目录内产品、实施了销售或提供、既未安全认证合格也未安全检测符合要求，且不存在“法律、行政法规另有规定”的特别法排斥。 -/
@[legal_model] def art63Applicable
    (inCatalogue soldOrProvided certifiedQualified inspectedCompliant specialLawOtherwise : FactStatus) :
    FactStatus :=
  let breach := inCatalogue.and (soldOrProvided.and (art25ClearanceMet certifiedQualified inspectedCompliant).not)
  breach.and specialLawOtherwise.not

/-- 第63条各项措施触发判断：前3项随本条适用即触发，后4项另须“情节严重”成立。 -/
@[legal_model] def art63MeasureTriggered
    (inCatalogue soldOrProvided certifiedQualified inspectedCompliant specialLawOtherwise serious : FactStatus)
    (m : Art63Measure) : FactStatus :=
  let base := art63Applicable inCatalogue soldOrProvided certifiedQualified inspectedCompliant specialLawOtherwise
  match m with
  | .orderStopSupply | .warn | .confiscateProceeds => base
  | .suspendBusiness | .rectifyByClosure | .revokeBusinessPermit | .revokeBusinessLicense => base.and serious

/-- 第63条罚款幅度（单位：人民币分）：
- 没有违法所得或者违法所得不足十万元（`< 10_000_000` 分）：2万元—10万元（`[2_000_000, 10_000_000]`）；
- 违法所得十万元以上（`≥ 10_000_000` 分）：违法所得1倍—5倍（`[proceedsFen, 5 * proceedsFen]`）。 -/
@[legal_model] def art63FineBand (proceedsFen : Nat) : FineBand :=
  if proceedsFen < art63ProceedsThresholdFen then
    ⟨art63FixedMinFen, art63FixedMaxFen⟩
  else
    ⟨proceedsFen, 5 * proceedsFen⟩

/-- 判断给定罚款金额（分）是否落入第63条对应违法所得档次的法定区间。 -/
@[legal_model] def art63FineAllowed (proceedsFen fineFen : Nat) : Bool :=
  (art63FineBand proceedsFen).contains fineFen

@[legal_model] def art63ApplicableModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art63Source
     methods := [.literal, .systematic]
     supporting := [⟨art25Source, .relatedProvision, "第63条以违反第25条为前提，故须认证与检测两路径均未通过。"⟩]
     conclusion := "目录内产品在未获安全认证合格且未获安全检测符合要求时销售或提供，且无其他法律、行政法规另有规定时，适用第63条。"
     scopeNote := "末句但书保留特别法律、行政法规（如商用密码等专门规范）的优先适用；未核查特别法时保持未定。"
     externalFacts :=
       ["产品是否属于目录内网络关键设备或网络安全专用产品",
        "是否实施销售或提供行为",
        "安全认证合格与安全检测符合要求状态",
        "是否存在另有规定的法律、行政法规"] },
   art63Applicable⟩

@[legal_model] def art63MeasureModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → Art63Measure → FactStatus) :=
  ⟨{ source := art63Source
     methods := [.literal]
     conclusion := "停止销售/提供、警告、没收违法所得为基本措施；暂停业务、停业整顿、吊销许可证或营业执照以情节严重为附加要件。"
     scopeNote := "“并可以”所涉可选裁量由行政机关在情节严重成立后决定，本模型仅判断法定触发前提。"
     externalFacts := ["是否构成情节严重"] },
   art63MeasureTriggered⟩

@[legal_model] def art63FineBandModel : LegalModel (Nat → FineBand) :=
  ⟨{ source := art63Source
     methods := [.literal]
     conclusion := "以违法所得十万元（含本数）为界，不足十万元（含无违法所得）处2万—10万元定额罚款，十万元以上处违法所得1倍—5倍罚款。"
     scopeNote := "以人民币分为精确整数单位；不涵盖第73条转致《行政处罚法》的减轻或不予处罚情形。"
     assumptions := ["“不足十万元”解释为严格小于 10_000_000 分，“十万元以上”解释为大于等于 10_000_000 分，“以上”“以下”含本数。"]
     externalFacts := ["经核定的违法所得金额（分）。"] },
   art63FineBand⟩

@[legal_model] def art63FineAllowedModel : LegalModel (Nat → Nat → Bool) :=
  ⟨art63FineBandModel.reading, art63FineAllowed⟩

/-- 第63条适用充要条件：目录内、已销售或提供、认证与检测均被否定、且确认无特别法另有规定。 -/
theorem art63_applicable_iff
    (inCat supplied cert insp special : FactStatus) :
    art63ApplicableModel.expected inCat supplied cert insp special = .established ↔
      inCat = .established ∧ supplied = .established ∧
        cert = .negated ∧ insp = .negated ∧ special = .negated := by
  cases inCat <;> cases supplied <;> cases cert <;> cases insp <;> cases special <;> decide

/-- 第63条末句但书排斥性：若存在法律、行政法规另有规定，第63条不适用。 -/
theorem art63_specialLaw_displaces
    (inCat supplied cert insp : FactStatus) :
    art63ApplicableModel.expected inCat supplied cert insp .established = .negated := by
  cases inCat <;> cases supplied <;> cases cert <;> cases insp <;> decide

/-- 第63条末句但书未查明保护：违法事实已成立但未核查特别法时，结论保持未定而非直接适用。 -/
theorem art63_specialLaw_unknown_pending :
    art63ApplicableModel.expected .established .established .negated .negated .undetermined =
      .undetermined := by
  decide

/-- 第63条情节严重隔离：基本措施不依赖 `serious`，四项加重措施须基本前提与 `serious` 同成立。 -/
theorem art63_measure_iff
    (inCat supplied cert insp special serious : FactStatus) (m : Art63Measure) :
    art63MeasureModel.expected inCat supplied cert insp special serious m = .established ↔
      art63ApplicableModel.expected inCat supplied cert insp special = .established ∧
        (m ∈ [Art63Measure.suspendBusiness, .rectifyByClosure, .revokeBusinessPermit, .revokeBusinessLicense] →
          serious = .established) := by
  cases m <;>
    simp [art63MeasureModel, art63ApplicableModel, art63MeasureTriggered,
      FactStatus.and_eq_established_iff]

/-- 第63条罚款区间完整刻画：精确区分不足10万元定额档与10万元以上倍数档，零空隙、无重叠归属。 -/
theorem art63_fineAllowed_iff (proceedsFen fineFen : Nat) :
    art63FineAllowedModel.expected proceedsFen fineFen = true ↔
      (proceedsFen < 10_000_000 ∧ 2_000_000 ≤ fineFen ∧ fineFen ≤ 10_000_000) ∨
      (10_000_000 ≤ proceedsFen ∧ proceedsFen ≤ fineFen ∧ fineFen ≤ 5 * proceedsFen) := by
  dsimp only [art63FineAllowedModel, art63FineAllowed, art63FineBand, FineBand.contains]
  split
  · rename_i h
    have hlt : proceedsFen < 10_000_000 := h
    simp only [Bool.and_eq_true, art63FixedMinFen, art63FixedMaxFen]
    constructor
    · rintro ⟨h1, h2⟩
      exact Or.inl ⟨hlt, of_decide_eq_true h1, of_decide_eq_true h2⟩
    · rintro (⟨_, h1, h2⟩ | ⟨hge, _, _⟩)
      · exact ⟨decide_eq_true h1, decide_eq_true h2⟩
      · omega
  · rename_i h
    have hge : 10_000_000 ≤ proceedsFen := Nat.le_of_not_lt h
    simp only [Bool.and_eq_true]
    constructor
    · rintro ⟨h1, h2⟩
      exact Or.inr ⟨hge, of_decide_eq_true h1, of_decide_eq_true h2⟩
    · rintro (⟨hlt, _, _⟩ | ⟨_, h1, h2⟩)
      · omega
      · exact ⟨decide_eq_true h1, decide_eq_true h2⟩

/-- 第63条任意违法所得（含0分）均给出非空正数区间，且最低罚款不低于2万元。 -/
theorem art63_fineBand_wellFormed (proceedsFen : Nat) :
    2_000_000 ≤ (art63FineBandModel.expected proceedsFen).minFen ∧
      (art63FineBandModel.expected proceedsFen).minFen ≤ (art63FineBandModel.expected proceedsFen).maxFen := by
  dsimp only [art63FineBandModel, art63FineBand]
  split
  · simp only [art63FixedMinFen, art63FixedMaxFen]; omega
  · rename_i h
    have hge : 10_000_000 ≤ proceedsFen := Nat.le_of_not_lt h
    dsimp only
    omega

/-- 第63条在10万元（10,000,000分）临界点的1分钱切档跳跃：
9,999,999分对应 `[2万, 10万]`，10,000,000分对应 `[10万, 50万]`；
违法所得增加1分钱，法定下限跃升8万元、上限跃升40万元，而10万元是两侧唯一共同允许的罚款额。 -/
theorem art63_threshold_cliff :
    art63FineBandModel.expected 9_999_999 = ⟨2_000_000, 10_000_000⟩ ∧
      art63FineBandModel.expected 10_000_000 = ⟨10_000_000, 50_000_000⟩ ∧
      (art63FineBandModel.expected 10_000_000).minFen - (art63FineBandModel.expected 9_999_999).minFen = 8_000_000 ∧
      (art63FineBandModel.expected 10_000_000).maxFen - (art63FineBandModel.expected 9_999_999).maxFen = 40_000_000 ∧
      ∀ fineFen : Nat,
        (art63FineAllowedModel.expected 9_999_999 fineFen = true ∧
          art63FineAllowedModel.expected 10_000_000 fineFen = true) ↔ fineFen = 10_000_000 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro fineFen
  rw [art63_fineAllowed_iff, art63_fineAllowed_iff]
  omega

/-- 第63条罚款上下限随违法所得单调不减（无上下限倒挂）。 -/
theorem art63_fineBand_monotone {p1 p2 : Nat} (h : p1 ≤ p2) :
    (art63FineBandModel.expected p1).minFen ≤ (art63FineBandModel.expected p2).minFen ∧
      (art63FineBandModel.expected p1).maxFen ≤ (art63FineBandModel.expected p2).maxFen := by
  dsimp only [art63FineBandModel, art63FineBand]
  split <;> split
  · simp only [art63FixedMinFen, art63FixedMaxFen]; omega
  · rename_i h1 h2
    have hge2 : 10_000_000 ≤ p2 := Nat.le_of_not_lt h2
    simp only [art63FixedMinFen, art63FixedMaxFen]; omega
  · rename_i h1 h2
    have hge1 : 10_000_000 ≤ p1 := Nat.le_of_not_lt h1
    have hlt2 : p2 < 10_000_000 := h2
    omega
  · dsimp only; omega

/-! ## 四、关键信息基础设施采购国家安全审查与使用罚则（第37条、第67条） -/

@[legal_source] def art37Source : LawSource.SourceText where
  provision := ⟨.registered "cn_05_048", "2025-10-28", 37, "1"⟩
  quotation := "关键信息基础设施的运营者采购网络产品和服务，可能影响国家安全的，应当通过国家网信部门会同国务院有关部门组织的国家安全审查。"

@[legal_source] def art67Source : LawSource.SourceText where
  provision := ⟨.registered "cn_05_048", "2025-10-28", 67, "1"⟩
  quotation := "关键信息基础设施的运营者违反本法第三十七条规定，使用未经安全审查或者安全审查未通过的网络产品或者服务的，由有关主管部门责令限期改正、停止使用、消除对国家安全的影响，处采购金额一倍以上十倍以下罚款，对直接负责的主管人员和其他直接责任人员处一万元以上十万元以下罚款。"

/-- 第37条与第67条涉及的国家安全审查状态。 -/
@[legal_model, legal_non_action] inductive SecurityReviewOutcome where
  /-- 未经安全审查（第67条） -/
  | unreviewed
  /-- 安全审查未通过（第67条） -/
  | failed
  /-- 通过国家网信部门会同国务院有关部门组织的国家安全审查（第37条） -/
  | passed
  /-- 审查状态尚未核定 -/
  | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "国家安全审查结果尚未核定的认识状态，不默认推定已通过或未通过"]
  SecurityReviewOutcome.unknown

@[legal_model] def listedReviewOutcomes : LegalModel (List SecurityReviewOutcome) :=
  ⟨{ source := art67Source
     methods := [.literal, .systematic]
     supporting := [⟨art37Source, .relatedProvision, "第37条规定应当通过国家网信部门会同国务院有关部门组织的国家安全审查。"⟩]
     conclusion := "合并第37条与第67条，法定审查结果包含未经安全审查、安全审查未通过和通过国家安全审查三类。"
     scopeNote := "不包含网络安全审查程序期限、附条件通过等部门规章细化情形。" },
   [.unreviewed, .failed, .passed]⟩

@[legal_model] def reviewOutcomeMapping :
    LegalModel.EnumerationMapping listedReviewOutcomes :=
  { entries :=
      [("未经安全审查", [.unreviewed]),
       ("安全审查未通过", [.failed]),
       ("通过国家网信部门会同国务院有关部门组织的国家安全审查", [.passed])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第67条明列的非罚款类行政处置措施。 -/
@[legal_model, legal_action] inductive Art67Measure where
  /-- 责令限期改正 -/
  | orderRectifyInTime
  /-- 停止使用 -/
  | stopUse
  /-- 消除对国家安全的影响 -/
  | eliminateImpact
  deriving DecidableEq, Repr

@[legal_model] def art67ListedMeasures : LegalModel (List Art67Measure) :=
  ⟨{ source := art67Source
     methods := [.literal]
     conclusion := "第67条规定由有关主管部门责令限期改正、停止使用、消除对国家安全的影响。"
     scopeNote := "仅枚举非罚款类处置措施，单位与个人罚款另以精确区间模型刻画。" },
   [.orderRectifyInTime, .stopUse, .eliminateImpact]⟩

@[legal_model] def art67MeasureMapping :
    LegalModel.EnumerationMapping art67ListedMeasures :=
  { entries :=
      [("责令限期改正", [.orderRectifyInTime]),
       ("停止使用", [.stopUse]),
       ("消除对国家安全的影响", [.eliminateImpact])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第67条动作枚举到跨专题共享动作词汇的本条解释适配。 -/
@[legal_model] def art67ActionConcepts :
    LegalModel (Art67Measure → List Action) :=
  ⟨art67ListedMeasures.reading,
   fun
     | .orderRectifyInTime => [.takeMeasure]
     | .stopUse => [.takeMeasure]
     | .eliminateImpact => [.takeMeasure]⟩

/-- 第67条个人罚款的法定责任主体类别。 -/
@[legal_model, legal_non_action] inductive Art67LiablePerson where
  /-- 直接负责的主管人员 -/
  | directSupervisor
  /-- 其他直接责任人员 -/
  | otherDirectResponsible
  deriving DecidableEq, Repr

@[legal_model] def art67ListedLiablePersons : LegalModel (List Art67LiablePerson) :=
  ⟨{ source := art67Source
     methods := [.literal]
     conclusion := "第67条同时追究直接负责的主管人员和其他直接责任人员的个人罚款责任。"
     scopeNote := "具体人员在单位内部是否属于上述两类主体须结合组织职责与个案事实核定。" },
   [.directSupervisor, .otherDirectResponsible]⟩

@[legal_model] def art67LiablePersonMapping :
    LegalModel.EnumerationMapping art67ListedLiablePersons :=
  { entries :=
      [("直接负责的主管人员", [.directSupervisor]),
       ("其他直接责任人员", [.otherDirectResponsible])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 国家安全审查结果是否属于“未经安全审查或者安全审查未通过”。 -/
@[legal_model] def reviewDeficient : SecurityReviewOutcome → FactStatus
  | .unreviewed => .established
  | .failed => .established
  | .passed => .negated
  | .unknown => .undetermined

/-- 第37条国家安全审查义务触发条件：落入本法范围、主体为关基运营者、实施采购网络产品和服务、且可能影响国家安全。 -/
@[legal_model] def art37ReviewRequired
    (cat : NetworkCategory) (isCiiOperator procuring mayAffectNatSec : FactStatus) : FactStatus :=
  FactStatus.all [subjectToCybersecurityLaw cat, isCiiOperator, procuring, mayAffectNatSec]

/-- 违反第37条审查义务：第37条审查义务触发，且审查结果为未经安全审查或安全审查未通过。 -/
@[legal_model] def art37DutyBreached
    (cat : NetworkCategory) (isCiiOperator procuring mayAffectNatSec : FactStatus)
    (review : SecurityReviewOutcome) : FactStatus :=
  (art37ReviewRequired cat isCiiOperator procuring mayAffectNatSec).and (reviewDeficient review)

/-- 第67条处罚触发条件：在违反第37条规定的基础上，实际“使用”了未经安全审查或者安全审查未通过的网络产品或者服务。 -/
@[legal_model] def art67PenaltyTriggered
    (cat : NetworkCategory) (isCiiOperator procuring mayAffectNatSec used : FactStatus)
    (review : SecurityReviewOutcome) : FactStatus :=
  (art37DutyBreached cat isCiiOperator procuring mayAffectNatSec review).and used

/-- 第67条单位罚款幅度：采购金额一倍以上十倍以下（单位：人民币分）。 -/
@[legal_model] def art67EntityFineBand (procurementAmountFen : Nat) : FineBand :=
  ⟨procurementAmountFen, 10 * procurementAmountFen⟩

/-- 第67条责任人员罚款幅度：一万元以上十万元以下（`[1_000_000, 10_000_000]` 分），不因责任人类别而异。 -/
@[legal_model] def art67PersonFineBand (_ : Art67LiablePerson) : FineBand :=
  ⟨1_000_000, 10_000_000⟩

@[legal_model] def art37ReviewModel :
    LegalModel (NetworkCategory → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art37Source
     methods := [.literal, .systematic]
     supporting := [⟨art79Source, .relatedProvision, "涉密网络仍须遵守本法。"⟩,
                    ⟨art80Source, .relatedProvision, "军事网络由中央军委另行规定。"⟩]
     conclusion := "本法适用范围内，关键信息基础设施运营者采购可能影响国家安全的网络产品和服务时，负有通过国家安全审查的义务。"
     scopeNote := "“可能影响国家安全”与关基认定依《关键信息基础设施安全保护条例》《网络安全审查办法》等配套规范外部认定。"
     externalFacts := ["关键信息基础设施运营者身份", "采购网络产品和服务事实", "是否可能影响国家安全"] },
   art37ReviewRequired⟩

@[legal_model] def art37BreachModel :
    LegalModel (NetworkCategory → FactStatus → FactStatus → FactStatus → SecurityReviewOutcome → FactStatus) :=
  ⟨{ source := art37Source
     methods := [.literal, .systematic]
     supporting := [⟨art67Source, .relatedProvision, "第67条将未履行审查义务具体表述为未经安全审查或者安全审查未通过。"⟩]
     conclusion := "第37条审查义务成立且未经安全审查或安全审查未通过的，构成违反第37条义务。"
     scopeNote := "仅判定违反第37条本身，是否触发第67条处罚另须审查是否已“使用”。" },
   art37DutyBreached⟩

@[legal_model] def art67PenaltyModel :
    LegalModel (NetworkCategory → FactStatus → FactStatus → FactStatus → FactStatus → SecurityReviewOutcome → FactStatus) :=
  ⟨{ source := art67Source
     methods := [.literal, .systematic]
     supporting := [⟨art37Source, .relatedProvision, "第67条以违反第37条规定为前提，并附加“使用”要件。"⟩]
     conclusion := "第67条处罚同时要求违反第37条且已实际使用涉案网络产品或服务。"
     scopeNote := "未对“使用”作扩张解释；仅采购尚未投入使用时是否可适用其他条款或责令措施留待法学复核。"
     externalFacts := ["涉案网络产品或服务是否已实际使用"] },
   art67PenaltyTriggered⟩

@[legal_model] def art67EntityFineBandModel : LegalModel (Nat → FineBand) :=
  ⟨{ source := art67Source
     methods := [.literal]
     conclusion := "对关键信息基础设施运营者处采购金额一倍以上十倍以下罚款。"
     scopeNote := "按字面以采购金额（分）计算；当采购金额为0分（如无偿获取、开源或零元赠与）时，字面公式退化为 `[0, 0]`，不自行推定市场公允价值替代基数。"
     assumptions := ["“一倍以上十倍以下”按精确整数分闭区间 `[amount, 10 * amount]` 建模。"]
     externalFacts := ["经核定的采购金额（分）。"] },
   art67EntityFineBand⟩

@[legal_model] def art67PersonFineBandModel : LegalModel (Art67LiablePerson → FineBand) :=
  ⟨{ source := art67Source
     methods := [.literal]
     conclusion := "对直接负责的主管人员和其他直接责任人员处一万元以上十万元以下罚款。"
     scopeNote := "两类责任人员法定幅度相同；个案具体裁量及第73条减轻情形另计。" },
   art67PersonFineBand⟩

/-- 第37条审查义务充要条件。 -/
theorem art37_reviewRequired_iff
    (cat : NetworkCategory) (cii proc natSec : FactStatus) :
    art37ReviewModel.expected cat cii proc natSec = .established ↔
      (cat = .general ∨ cat = .stateSecret) ∧
        cii = .established ∧ proc = .established ∧ natSec = .established := by
  cases cat <;> cases cii <;> cases proc <;> cases natSec <;> decide

/-- 第67条处罚触发充要条件：须同时满足第37条审查义务、审查未通过或未经审查、以及实际使用。 -/
theorem art67_penalty_iff
    (cat : NetworkCategory) (cii proc natSec used : FactStatus) (rev : SecurityReviewOutcome) :
    art67PenaltyModel.expected cat cii proc natSec used rev = .established ↔
      (cat = .general ∨ cat = .stateSecret) ∧
        cii = .established ∧ proc = .established ∧ natSec = .established ∧
        (rev = .unreviewed ∨ rev = .failed) ∧ used = .established := by
  cases cat <;> cases cii <;> cases proc <;> cases natSec <;> cases used <;> cases rev <;> decide

/-- 反隐藏冲突边界（第37条“采购”× 第67条“使用”要件落差）：
关基运营者已采购可能影响国家安全的网络产品/服务且未经审查或审查未通过时，已违反第37条义务，
但在尚未实际“使用”（`used = .negated`）的情形下，不触发第67条处罚。 -/
theorem art37_art67_procured_unused_gap (rev : SecurityReviewOutcome)
    (hRev : rev = .unreviewed ∨ rev = .failed) :
    art37BreachModel.expected .general .established .established .established rev = .established ∧
      art67PenaltyModel.expected .general .established .established .established .negated rev = .negated := by
  rcases hRev with rfl | rfl <;> decide

/-- 第67条单位罚款充要条件。 -/
theorem art67_entityFine_iff (amountFen fineFen : Nat) :
    (art67EntityFineBandModel.expected amountFen).contains fineFen = true ↔
      amountFen ≤ fineFen ∧ fineFen ≤ 10 * amountFen := by
  simp only [art67EntityFineBandModel, art67EntityFineBand, FineBand.contains, Bool.and_eq_true]
  exact ⟨fun ⟨h1, h2⟩ => ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩,
    fun ⟨h1, h2⟩ => ⟨decide_eq_true h1, decide_eq_true h2⟩⟩

/-- 第67条个人罚款充要条件（两类责任主体均为1万—10万元）。 -/
theorem art67_personFine_iff (person : Art67LiablePerson) (fineFen : Nat) :
    (art67PersonFineBandModel.expected person).contains fineFen = true ↔
      1_000_000 ≤ fineFen ∧ fineFen ≤ 10_000_000 := by
  cases person <;>
    (simp only [art67PersonFineBandModel, art67PersonFineBand, FineBand.contains, Bool.and_eq_true];
     exact ⟨fun ⟨h1, h2⟩ => ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩,
       fun ⟨h1, h2⟩ => ⟨decide_eq_true h1, decide_eq_true h2⟩⟩)

/-- 反隐藏冲突边界（第67条零采购金额退化）：
若采购金额为 0 分（如免费、开源或零对价获取），字面 1 倍至 10 倍单位罚款区间退化为仅允许 0 分（不存在任何正数单位罚款），
而对直接负责的主管人员和其他直接责任人员仍适用 1 万元至 10 万元定额罚款。 -/
theorem art67_zero_procurement_collapse (person : Art67LiablePerson) :
    (∀ fineFen : Nat, (art67EntityFineBandModel.expected 0).contains fineFen = true ↔ fineFen = 0) ∧
      (art67PersonFineBandModel.expected person).minFen = 1_000_000 ∧
      (art67PersonFineBandModel.expected person).maxFen = 10_000_000 := by
  refine ⟨?_, by cases person <;> rfl, by cases person <;> rfl⟩
  intro fineFen
  rw [art67_entityFine_iff]
  omega

/-- 正采购金额性质：只要采购金额至少为 1 分，第67条单位罚款必为正数且区间非空。 -/
theorem art67_positive_procurement_positive_fine {amountFen fineFen : Nat}
    (hPos : 1 ≤ amountFen)
    (hIn : (art67EntityFineBandModel.expected amountFen).contains fineFen = true) :
    1 ≤ fineFen := by
  rw [art67_entityFine_iff] at hIn
  omega

/-! ## 五、从轻、减轻或者不予处罚转致《行政处罚法》（第73条，2025年新增） -/

@[legal_source] def art73Source : LawSource.SourceText where
  provision := ⟨.registered "cn_05_048", "2025-10-28", 73, "1"⟩
  quotation := "违反本法规定，但具有《中华人民共和国行政处罚法》规定的从轻、减轻或者不予处罚情形的，依照其规定从轻、减轻或者不予处罚。"

/-- 第73条明列的三类转致《行政处罚法》处理方式。 -/
@[legal_model, legal_non_action] inductive AdministrativePenaltyAdjustment where
  /-- 从轻 -/
  | lighter
  /-- 减轻 -/
  | mitigated
  /-- 不予处罚 -/
  | exempt
  deriving DecidableEq, Repr

@[legal_model] def art73ListedAdjustments : LegalModel (List AdministrativePenaltyAdjustment) :=
  ⟨{ source := art73Source
     methods := [.literal]
     conclusion := "第73条将《行政处罚法》规定的从轻、减轻、不予处罚三类情形引入本法处罚适用。"
     scopeNote := "具体构成要件及对法定最低罚款限额的突破幅度由《中华人民共和国行政处罚法》规定，不在此处展开。" },
   [.lighter, .mitigated, .exempt]⟩

@[legal_model] def art73AdjustmentMapping :
    LegalModel.EnumerationMapping art73ListedAdjustments :=
  { entries :=
      [("从轻", [.lighter]),
       ("减轻", [.mitigated]),
       ("不予处罚", [.exempt])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第73条转致条件：须同时存在违反本法规定及具有《行政处罚法》对应的从轻、减轻或不予处罚情形。 -/
@[legal_model] def art73ReferralApplies
    (violationEstablished adminPenaltyCircumstance : FactStatus)
    (_ : AdministrativePenaltyAdjustment) : FactStatus :=
  violationEstablished.and adminPenaltyCircumstance

@[legal_model] def art73ReferralModel :
    LegalModel (FactStatus → FactStatus → AdministrativePenaltyAdjustment → FactStatus) :=
  ⟨{ source := art73Source
     methods := [.literal]
     conclusion := "以违反本法规定且具有《行政处罚法》对应情形为前提，转致《行政处罚法》适用从轻、减轻或不予处罚。"
     scopeNote := "仅判定转致入口；未查明是否具有《行政处罚法》情形时保持未定，不得自动排除或自动适用减轻。"
     externalFacts := ["是否违反本法规定", "是否具有《中华人民共和国行政处罚法》规定的对应从轻、减轻或者不予处罚情形"] },
   art73ReferralApplies⟩

/-- 第73条转致充要条件。 -/
theorem art73_referral_iff (viol circ : FactStatus) (adj : AdministrativePenaltyAdjustment) :
    art73ReferralModel.expected viol circ adj = .established ↔
      viol = .established ∧ circ = .established := by
  cases viol <;> cases circ <;> cases adj <;> decide

/-- 无违法行为时不进入第73条转致，即便《行政处罚法》情形未核查。 -/
theorem art73_no_violation_negated (circ : FactStatus) (adj : AdministrativePenaltyAdjustment) :
    art73ReferralModel.expected .negated circ adj = .negated := by
  cases circ <;> cases adj <;> decide

/-! ## 六、模型临界点与边界回归样例（匿名 `example`） -/

-- 第25条：仅通过安全检测符合要求、安全认证未实施时，仍满足准入。
example : art25SupplyClearedModel.expected .criticalEquipment .established .negated .established = .established := by
  decide

-- 第63条：违法所得 0 分（无违法所得）与 9,999,999 分的端点回归（2万—10万元）。
example :
    art63FineAllowedModel.expected 0 1_999_999 = false ∧
    art63FineAllowedModel.expected 0 2_000_000 = true ∧
    art63FineAllowedModel.expected 0 10_000_000 = true ∧
    art63FineAllowedModel.expected 0 10_000_001 = false ∧
    art63FineAllowedModel.expected 9_999_999 2_000_000 = true ∧
    art63FineAllowedModel.expected 9_999_999 10_000_000 = true ∧
    art63FineAllowedModel.expected 9_999_999 10_000_001 = false := by
  decide

-- 第63条：违法所得 10,000,000 分（恰好10万元）与 10,000,001 分的端点回归（1倍—5倍）。
example :
    art63FineAllowedModel.expected 10_000_000 9_999_999 = false ∧
    art63FineAllowedModel.expected 10_000_000 10_000_000 = true ∧
    art63FineAllowedModel.expected 10_000_000 50_000_000 = true ∧
    art63FineAllowedModel.expected 10_000_000 50_000_001 = false ∧
    art63FineAllowedModel.expected 10_000_001 10_000_000 = false ∧
    art63FineAllowedModel.expected 10_000_001 10_000_001 = true ∧
    art63FineAllowedModel.expected 10_000_001 50_000_005 = true ∧
    art63FineAllowedModel.expected 10_000_001 50_000_006 = false := by
  decide

-- 第67条：采购金额 1 分、10 万元的单位罚款端点，以及个人罚款 1 万—10 万元端点。
example :
    (art67EntityFineBandModel.expected 1).contains 0 = false ∧
    (art67EntityFineBandModel.expected 1).contains 1 = true ∧
    (art67EntityFineBandModel.expected 1).contains 10 = true ∧
    (art67EntityFineBandModel.expected 1).contains 11 = false ∧
    (art67EntityFineBandModel.expected 10_000_000).contains 9_999_999 = false ∧
    (art67EntityFineBandModel.expected 10_000_000).contains 10_000_000 = true ∧
    (art67EntityFineBandModel.expected 10_000_000).contains 100_000_000 = true ∧
    (art67EntityFineBandModel.expected 10_000_000).contains 100_000_001 = false ∧
    (art67PersonFineBandModel.expected .directSupervisor).contains 999_999 = false ∧
    (art67PersonFineBandModel.expected .directSupervisor).contains 1_000_000 = true ∧
    (art67PersonFineBandModel.expected .otherDirectResponsible).contains 10_000_000 = true ∧
    (art67PersonFineBandModel.expected .otherDirectResponsible).contains 10_000_001 = false := by
  decide

-- 第67条 × 第80条：军事网络即便其他事实均满足，也不触发第37条与第67条。
example :
    art37ReviewModel.expected .military .established .established .established = .negated ∧
    art67PenaltyModel.expected .military .established .established .established .established .unreviewed = .negated := by
  decide

-- 第67条 × 第79条：涉密网络仍受第37条与第67条拘束。
example :
    art37ReviewModel.expected .stateSecret .established .established .established = .established ∧
    art67PenaltyModel.expected .stateSecret .established .established .established .established .failed = .established := by
  decide

/-! ## 七、NormVerify 逐条原文—规则机器对照投影（第25、37、63、67、73、79、80条） -/

@[legal_model] def art25CertDutyScope : LegalModel (List ClearancePath) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_048", "2025-10-28"⟩ (.ordinary 25) "1"
    "网络关键设备和网络安全专用产品应当按照相关国家标准的强制性要求，由具备资格的机构安全认证合格或者安全检测符合要求后，方可销售或者提供。").literalModel
    "网络关键设备和网络安全专用产品须经安全认证合格或安全检测符合要求后方可销售或提供。"
    "对应第25条前句强制认证或检测准入义务。"
    [.securityCertification, .securityInspection]

@[legal_model] def art25CertDutyMap : LegalModel.EnumerationMapping art25CertDutyScope :=
  art25CertDutyScope.mapAtoms
    [("网络关键设备和网络安全专用产品应当按照相关国家标准的强制性要求，由具备资格的机构安全认证合格", .securityCertification),
     ("或者安全检测符合要求后，方可销售或者提供", .securityInspection)]

theorem art25CertDutyMap_decode_pinned :
    art25CertDutyMap.decode "网络关键设备和网络安全专用产品应当按照相关国家标准的强制性要求，由具备资格的机构安全认证合格" = some [.securityCertification] ∧
    art25CertDutyMap.decode "或者安全检测符合要求后，方可销售或者提供" = some [.securityInspection] := by
  simp [art25CertDutyMap, LegalModel.mapAtoms, LegalModel.EnumerationMapping.ofAtoms, LegalModel.EnumerationMapping.decode]


@[norm_projection] def art25CertDutyProj : LegalModel.EnumerationProjection art25CertDutyScope :=
  art25CertDutyMap.statement .duty "网络关键设备和网络安全专用产品生产者、销售者"
    (decode := fun text => do
      guard (text == "网络关键设备和网络安全专用产品应当经具备资格的机构安全认证合格或者安全检测符合要求后方可销售或者提供")
      return art25CertDutyScope.expected)
    (prerequisites := ["相关国家标准有强制性要求"])

@[legal_model] def art25CatalogueScope : LegalModel (List ListedProductKind) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_048", "2025-10-28"⟩ (.ordinary 25) "1"
    "国家网信部门会同国务院有关部门制定、公布网络关键设备和网络安全专用产品目录，并推动安全认证和安全检测结果互认，避免重复认证、检测。").literalModel
    "国家网信部门会同国务院有关部门制定公布目录并推动认证检测结果互认。"
    "对应第25条后句目录制定与互认职权。"
    [.criticalEquipment, .specializedSecurityProduct]

@[legal_model] def art25CatalogueMap : LegalModel.EnumerationMapping art25CatalogueScope :=
  art25CatalogueScope.mapAtoms
    [("国家网信部门会同国务院有关部门制定、公布网络关键设备", .criticalEquipment),
     ("和网络安全专用产品目录，并推动安全认证和安全检测结果互认，避免重复认证、检测", .specializedSecurityProduct)]

theorem art25CatalogueMap_decode_pinned :
    art25CatalogueMap.decode "国家网信部门会同国务院有关部门制定、公布网络关键设备" = some [.criticalEquipment] ∧
    art25CatalogueMap.decode "和网络安全专用产品目录，并推动安全认证和安全检测结果互认，避免重复认证、检测" = some [.specializedSecurityProduct] := by
  simp [art25CatalogueMap, LegalModel.mapAtoms, LegalModel.EnumerationMapping.ofAtoms, LegalModel.EnumerationMapping.decode]


@[norm_projection] def art25CatalogueProj : LegalModel.EnumerationProjection art25CatalogueScope :=
  art25CatalogueMap.statement .authority "国家网信部门会同国务院有关部门"
    (decode := fun text => do
      guard (text == "制定、公布网络关键设备和网络安全专用产品目录，并推动安全认证和安全检测结果互认，避免重复认证、检测")
      return art25CatalogueScope.expected)

@[legal_model] def art37ClauseScope : LegalModel (List SecurityReviewOutcome) :=
  ⟨art37ReviewModel.reading, [.passed]⟩

@[legal_model] def art37ClauseMap : LegalModel.EnumerationMapping art37ClauseScope :=
  art37ClauseScope.mapSingleExplicit
    "关键信息基础设施的运营者采购网络产品和服务，可能影响国家安全的，应当通过国家网信部门会同国务院有关部门组织的国家安全审查"
    [.passed]

@[norm_projection] def art37ClauseProj : LegalModel.EnumerationProjection art37ClauseScope :=
  art37ClauseMap.statement .duty "关键信息基础设施的运营者"
    (decode := art37ClauseMap.decodeWrapped "关键信息基础设施的运营者采购网络产品和服务，可能影响国家安全的，应当")
    (prerequisites := ["采购网络产品和服务可能影响国家安全"])

@[legal_model, legal_non_action] inductive SupplyChainRuleClause where
  | art63PenaltyClause
  | art67PenaltyClause
  | art73ExemptionClause
  deriving DecidableEq, Repr

@[legal_model] def art63ClauseScope : LegalModel (List SupplyChainRuleClause) :=
  ⟨art63ListedMeasures.reading, [.art63PenaltyClause]⟩

@[legal_model] def art63ClauseMap : LegalModel.EnumerationMapping art63ClauseScope :=
  art63ClauseScope.mapSingleExplicit
    "违反本法第二十五条规定，销售或者提供未经安全认证、安全检测或者安全认证不合格、安全检测不符合要求的网络关键设备和网络安全专用产品的，由有关主管部门责令停止销售或者提供，给予警告，没收违法所得；没有违法所得或者违法所得不足十万元的，并处二万元以上十万元以下罚款；违法所得十万元以上的，并处违法所得一倍以上五倍以下罚款；情节严重的，并可以责令暂停相关业务、停业整顿、吊销相关业务许可证或者吊销营业执照。法律、行政法规另有规定的，依照其规定"
    [.art63PenaltyClause]

@[norm_projection] def art63ClauseProj : LegalModel.EnumerationProjection art63ClauseScope :=
  art63ClauseMap.statement .penalty
    "违反本法第二十五条规定，销售或者提供未经安全认证、安全检测或者安全认证不合格、安全检测不符合要求的网络关键设备和网络安全专用产品的单位或个人"
    (decode := fun text => do
      guard (text == "由有关主管部门责令停止销售或者提供，给予警告，没收违法所得，并处罚款；情节严重的，并可以责令暂停相关业务、停业整顿、吊销相关业务许可证或者吊销营业执照")
      return art63ClauseScope.expected)
    (prerequisites :=
      ["违反本法第二十五条规定",
       "销售或者提供未经安全认证、安全检测或者安全认证不合格、安全检测不符合要求的网络关键设备和网络安全专用产品"])
    (exceptions := ["法律、行政法规另有规定的，依照其规定"])
    (quantityConstraint := some
      "没有违法所得或者违法所得不足十万元的，并处二万元以上十万元以下罚款；违法所得十万元以上的，并处违法所得一倍以上五倍以下罚款")

@[legal_model] def art67ClauseScope : LegalModel (List SupplyChainRuleClause) :=
  ⟨art67ListedMeasures.reading, [.art67PenaltyClause]⟩

@[legal_model] def art67ClauseMap : LegalModel.EnumerationMapping art67ClauseScope :=
  art67ClauseScope.mapSingleExplicit
    "关键信息基础设施的运营者违反本法第三十七条规定，使用未经安全审查或者安全审查未通过的网络产品或者服务的，由有关主管部门责令限期改正、停止使用、消除对国家安全的影响，处采购金额一倍以上十倍以下罚款，对直接负责的主管人员和其他直接责任人员处一万元以上十万元以下罚款"
    [.art67PenaltyClause]

@[norm_projection] def art67ClauseProj : LegalModel.EnumerationProjection art67ClauseScope :=
  art67ClauseMap.statement .penalty "关键信息基础设施的运营者"
    (decode := fun text => do
      guard (text == "违反本法第三十七条规定，使用未经安全审查或者安全审查未通过的网络产品或者服务的，由有关主管部门责令限期改正、停止使用、消除对国家安全的影响，处以罚款")
      return art67ClauseScope.expected)
    (prerequisites := ["违反本法第三十七条规定", "使用未经安全审查或者安全审查未通过的网络产品或者服务"])
    (quantityConstraint := some "处采购金额一倍以上十倍以下罚款，对直接负责的主管人员和其他直接责任人员处一万元以上十万元以下罚款")

@[legal_model] def art73ClauseScope : LegalModel (List SupplyChainRuleClause) :=
  ⟨art73ListedAdjustments.reading, [.art73ExemptionClause]⟩

@[legal_model] def art73ClauseMap : LegalModel.EnumerationMapping art73ClauseScope :=
  art73ClauseScope.mapSingleExplicit
    "违反本法规定，但具有《中华人民共和国行政处罚法》规定的从轻、减轻或者不予处罚情形的，依照其规定从轻、减轻或者不予处罚"
    [.art73ExemptionClause]

@[norm_projection] def art73ClauseProj : LegalModel.EnumerationProjection art73ClauseScope :=
  art73ClauseMap.statement .exemption "违反本法规定的行为人"
    (decode := fun text => do
      guard (text == "依照《中华人民共和国行政处罚法》的规定从轻、减轻或者不予处罚")
      return art73ClauseScope.expected)
    (prerequisites := ["违反本法规定", "具有《中华人民共和国行政处罚法》规定的从轻、减轻或者不予处罚情形"])

@[legal_model] def art79ClauseScope : LegalModel (List NetworkCategory) :=
  art79Source.literalModel
    "存储、处理涉及国家秘密信息的网络的运行安全保护，除应当遵守本法外，还应当遵守保密法律、行政法规的规定。"
    "对应第79条涉密网络叠加适用保密法律法规义务。"
    [.stateSecret]

@[legal_model] def art79ClauseMap : LegalModel.EnumerationMapping art79ClauseScope :=
  art79ClauseScope.mapSingleExplicit "存储、处理涉及国家秘密信息的网络的运行安全保护，除应当遵守本法外，还应当遵守保密法律、行政法规的规定" [.stateSecret]

@[norm_projection] def art79ClauseProj : LegalModel.EnumerationProjection art79ClauseScope :=
  art79ClauseMap.statement .duty "存储、处理涉及国家秘密信息的网络的运营者"
    (decode := art79ClauseMap.decodeWrapped "存储、处理涉及国家秘密信息的网络的运行安全保护，")
    (prerequisites := ["存储、处理涉及国家秘密信息的网络"])

@[legal_model] def art80ClauseScope : LegalModel (List NetworkCategory) :=
  art80Source.literalModel
    "军事网络的安全保护，由中央军事委员会另行规定。"
    "对应第80条军事网络安全保护另行规定条款。"
    [.military]

@[legal_model] def art80ClauseMap : LegalModel.EnumerationMapping art80ClauseScope :=
  art80ClauseScope.mapSingleExplicit "军事网络的安全保护，由中央军事委员会另行规定" [.military]

@[norm_projection] def art80ClauseProj : LegalModel.EnumerationProjection art80ClauseScope :=
  art80ClauseMap.statement .other "中央军事委员会"
    (decode := art80ClauseMap.decodeExact
      "军事网络的安全保护由中央军事委员会另行规定"
      "军事网络的安全保护，由中央军事委员会另行规定")
    (territorialScope := some "军事网络的安全保护")

end CnLaw.Semantics.Cybersecurity.SupplyChainReview
