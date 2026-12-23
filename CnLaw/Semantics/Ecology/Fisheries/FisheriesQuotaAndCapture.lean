import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.Interpretation
import CnLaw.Semantics.Ecology.Fisheries.FisheriesGovernanceAndAquaculture
import CnLaw.Semantics.Ecology.Fisheries.Catch

/-!
# 中华人民共和国渔业法（2025-12-27 修订，2026-05-01 施行）· 捕捞限额缺口、三无船舶与渔业资源保护

官方法源：全国人大常委会 2025-12-27 修订通过、2026-05-01 施行文本
（生态环境部公布版 https://www.mee.gov.cn/ywgz/fgbz/fl/202609/t20260908_1165306.shtml，
与仓库固定镜像 `lexifina/china-law@8cfb75cf` `法律/渔业法` 逐字核对一致）。

## 建模范围与阅读导航
本模块覆盖《渔业法》第三章未覆盖条款（第30、37—39条）与第四章未覆盖条款（第40—43、46—52条），共15条，
并按“反隐藏冲突铁律”对全部三条《渔业法》全国审计待复核线索给出纯内核证明：
1. **第30条捕捞限额制度与两项纯内核缺口/死锁证明**：
   - **线索 `6ffb54ecead4`**：第2条涵盖全部内水，第30条第1款宣示对渔业资源实行捕捞限额制度；但第30条第2款仅对海洋管辖海域（国务院渔业渔政主管部门确定，报国务院批准）与国家确定的重要江河、湖泊（有关省级人民政府确定或者协商确定）两类对象**条内直接写明**捕捞限额总量确定机关，第4款则将特殊种类渔业资源的捕捞限额管理**转致**国务院渔业渔政主管部门的有关规定（条内存在管理转致路径，但规则制定者不等同于条内直接写明之总量确定主体，须核配套规定，且不得从转致推定无授权），非国家确定之其他内水（如普通水库）在第30条第2、4款条内既未直接写明总量确定主体亦未设转致管理路径（条内未列不直接断言全法体系无授权）。模型将“条内管理路径”与“条内直接写明总量确定主体（三态，特殊种类为 `.undetermined` 待核配套规定）”严格区分，先独立界定普遍适用读法与限缩适用读法的适用范围，再对四类对象全称证成两读法在适用要求、条内管理路径满足性与直接总量确定主体口径上的精确分歧域均恰为 `otherInlandWater`；
   - **线索 `32fa566d7b56`**：跨省国家确定重要江河、湖泊的捕捞限额总量由有关省级政府“确定或者协商确定”，未像第7条第3款那样设置协商不成由上一级主管部门裁决的兜底机制——分别证明“共同协商读法下的僵局无解（`none`）”与“各自确定读法下的总量不唯一冲突（`100 ≠ 200`）”，并与第7条第3款形成直接体系对照定理；
   - **第30条第3款**：超额核减次年指标精确算术模型及单调性定理；
2. **第45条第3—4款授权清单不对称（对应线索 `10ebf933f47e`）**：在不修改既有 `Fisheries/Catch.lean` 的前提下，证明第45条第3款明列四项授权制定事项（禁用捕捞方法、禁用渔具目录、最小网目尺寸、推荐渔具目录）并未包含第4款“幼鱼比例”；
3. **第37—39条**：三无船舶（无船名船号、无渔业船舶证书、无船籍港）严格合取禁令及三类补给/六类渔获物流转禁令、渔港改功能/性质/范围征求意见义务、远洋渔业扶持；
4. **第40—43条、第46—52条**：海洋与非海洋重要渔业水域划定与规划环评专题、水产种质资源保护区禁捕/禁占/禁设排污口、种质资源主权与首次进口生物安全评估、增殖放流与保护费、苗种/怀卵亲本禁捕与误捕放生及五类特别批准例外、涉渔水工程“三同时”及保护区专题论证、最低水位线与生态调度、禁围湖造田、水下爆破施工事前协商与赔偿、禁向开放水域投放外来种/杂交种、珍贵濒危水生野生动物救护报告义务。
-/

namespace CnLaw.Semantics.Ecology.Fisheries.FisheriesQuotaAndCapture
open CnLaw CnLaw.Organization
open CnLaw.Semantics.Ecology.Fisheries.FisheriesGovernanceAndAquaculture

/-! ## 第一部分：第30条捕捞限额制度与两项反隐藏缺口/死锁证明（`6ffb54ecead4` & `32fa566d7b56`） -/

/-- 第30条捕捞限额水域/物种分类（含第2条涵盖但第30条第2款未明列之“其他内水”）。 -/
@[legal_model, legal_non_action] inductive QuotaWaterClass where
  | marineJurisdictionalWaters
  | nationalImportantRiverOrLake
  | specialSpeciesResource
  | otherInlandWater
  deriving DecidableEq, Repr

attribute [legal_auxiliary "属于第2条内水范围但不在第30条第2款“国家确定的重要江河、湖泊”清单内的普通江河、湖泊、水库，用于检验第30条授权覆盖边界"] QuotaWaterClass.otherInlandWater

@[legal_model] def art30ListedQuotaClasses : LegalModel (List QuotaWaterClass) :=
  ⟨{ source := .inEdition ⟨"cn_07_004", "2026-05-01"⟩ (.ordinary 30) "2"
        "中华人民共和国内海、领海、专属经济区和其他管辖海域的捕捞限额总量由国务院渔业渔政主管部门确定，报国务院批准后逐级分解下达；国家确定的重要江河、湖泊的捕捞限额总量由有关省、自治区、直辖市人民政府确定或者协商确定，逐级分解下达，并向国务院渔业渔政主管部门报告。捕捞限额总量的分配应当体现公平、公正的原则，分配办法和分配结果应当向社会公开，并接受监督。"
     supporting :=
       [⟨.inEdition ⟨"cn_07_004", "2026-05-01"⟩ (.ordinary 30) "4"
          "特殊种类渔业资源的捕捞限额管理，按照国务院渔业渔政主管部门的有关规定执行。",
          .relatedProvision, "第30条第4款特殊种类渔业资源捕捞限额管理转致规定。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第30条第2款与第4款条内明列三类限额管理对象：海洋管辖海域与国家确定的重要江河、湖泊在第2款直接写明总量确定机关，特殊种类渔业资源在第4款转致国务院渔业渔政主管部门有关规定。"
     scopeNote := "非国家确定之其他内水（如普通县域大型水库）未被明列于第2款与第4款；第4款转致管理与第2款直接写明总量确定主体须在模型中严格区分。" },
   [.marineJurisdictionalWaters, .nationalImportantRiverOrLake, .specialSpeciesResource]⟩

@[legal_model] def art30QuotaClassMapping : LegalModel.EnumerationMapping art30ListedQuotaClasses where
  entries :=
    [("中华人民共和国内海、领海、专属经济区和其他管辖海域", [.marineJurisdictionalWaters]),
     ("国家确定的重要江河、湖泊", [.nationalImportantRiverOrLake]),
     ("特殊种类渔业资源", [.specialSpeciesResource])]

/-- 第30条第2款条内直接写明的捕捞限额总量法定确定机关（不含第4款仅作管理转致的规则制定主体）。 -/
@[legal_model, legal_non_action] inductive QuotaSettingOrgan where
  | stateCouncilFisheriesDeptApprovedByCabinet
  | relevantProvincialGovernments
  deriving DecidableEq, Repr

@[legal_model] def art30Organs : LegalModel (List QuotaSettingOrgan) :=
  ⟨{ source := art30ListedQuotaClasses.reading.source
     methods := [.literal]
     conclusion := "第30条第2款条内直接写明的捕捞限额总量确定机关为两类：国务院渔业渔政主管部门（报国务院批准）与有关省、自治区、直辖市人民政府；第4款特殊种类仅转致部门有关规定，不在此处径认规则制定者等同总量确定者。"
     scopeNote := "仅列第30条第2款直接写明之总量确定机关。" },
   [.stateCouncilFisheriesDeptApprovedByCabinet, .relevantProvincialGovernments]⟩

@[legal_model] def art30OrganMapping : LegalModel.EnumerationMapping art30Organs where
  entries :=
    [("国务院渔业渔政主管部门确定，报国务院批准", [.stateCouncilFisheriesDeptApprovedByCabinet]),
     ("有关省、自治区、直辖市人民政府确定或者协商确定", [.relevantProvincialGovernments])]

/-- 第30条第2、4款条内限额管理路径三分：
- `directQuotaAuthority organ`：第30条第2款条内直接写明捕捞限额总量确定机关；
- `delegatedToCompanionRules`：第30条第4款将特殊种类渔业资源限额管理转致国务院渔业渔政主管部门有关规定（存在条内管理转致路径，但总量确定主体须核配套规定，既不径认条内已直接写明确定主体，亦不得从转致推定无授权）；
- `unlistedInArt30`：第30条第2、4款条内既未直接写明总量确定机关，亦未设置转致管理路径（仅反映本条条内未列，不直接断言全法体系无授权）。 -/
@[legal_auxiliary "第30条第2、4款限额管理路径三分结果类型（区分第2款直接确定机关、第4款转致配套规定及条内未列），各水域分类与第2款直接确定机关均已由 art30ListedQuotaClasses 与 art30Organs 绑定原文枚举"]
inductive Art30ManagementPath where
  | directQuotaAuthority (organ : QuotaSettingOrgan)
  | delegatedToCompanionRules
  | unlistedInArt30
  deriving DecidableEq, Repr

/-- 按第30条第2、4款条内明文解析四类水域/资源的限额管理路径。 -/
@[legal_model] def art30QuotaAuthority : QuotaWaterClass → Art30ManagementPath
  | .marineJurisdictionalWaters => .directQuotaAuthority .stateCouncilFisheriesDeptApprovedByCabinet
  | .nationalImportantRiverOrLake => .directQuotaAuthority .relevantProvincialGovernments
  | .specialSpeciesResource => .delegatedToCompanionRules
  | .otherInlandWater => .unlistedInArt30

@[legal_model] def art30AuthorityModel : LegalModel (QuotaWaterClass → Art30ManagementPath) :=
  ⟨{ source := art30ListedQuotaClasses.reading.source
     supporting :=
       [⟨.inEdition ⟨"cn_07_004", "2026-05-01"⟩ (.ordinary 30) "1"
          "国家根据捕捞量低于渔业资源增长量的原则，确定渔业资源的总可捕捞量，实行捕捞限额制度。国务院渔业渔政主管部门依法组织渔业资源的调查和评估，为实行捕捞限额制度提供科学依据。",
          .relatedProvision, "第30条第1款普遍宣示实行捕捞限额制度。"⟩] ++
       art30ListedQuotaClasses.reading.supporting
     methods := [.literal, .systematic]
     conclusion := "第30条第2款对海洋管辖海域与国家确定的重要江河湖泊直接写明总量确定机关；第4款对特殊种类渔业资源采用“按照国务院渔业渔政主管部门的有关规定执行”的转致管理路径（独立于第2款已明列机关，总量确定主体待核配套规定，不得从转致推无授权）；非清单普通内水在第30条第2、4款条内未明列（`unlistedInArt30`，不据条内未列直接断言全法体系无授权）。"
     scopeNote := "对应全国审计线索 6ffb54ecead4；普通内水是否须配置第30条限额管理路径与确定主体，以下列区分“条内管理路径”与“条内直接总量确定主体”的双竞争读法并列呈现。" },
   art30QuotaAuthority⟩

/-- 第30条双竞争读法独立适用条件、条内管理路径与直接总量确定主体比对输出：
- `universalRequiresPath`（普遍适用读法）：第30条第1款普遍适用于第2条涵盖的全部四类水域/资源（恒 `true`）；
- `scopedRequiresPath`（第2、4款限缩适用读法）：仅第30条第2、4款明列的三类对象须配置第30条限额管理路径，非清单普通内水不纳入本条覆盖（`w != .otherInlandWater`）；
- `hasTextualManagementPath`：第30条第2、4款条内是否明列了限额管理路径（含第2款直接确定机关与第4款转致管理规定）；
- `directAuthorityNamedInArt30`：第30条条内是否**直接写明**捕捞限额总量确定主体（三态：海洋与重要江河湖泊为 `.established`；特殊种类仅作第4款转致，未核配套规定时为 `.undetermined`，既不径认已直接写明主体亦不从转致推无授权；非清单普通内水在条内未列为 `.negated`，仅指条内未列不推全法无授权）；
- `universalManagementPathSatisfied` / `scopedManagementPathSatisfied`：按“存在条内管理路径”口径衡量两读法是否满足；
- `universalDirectAuthorityMet` / `scopedDirectAuthorityMet`：按“总量确定主体是否已由本条直接明确”口径衡量两读法状态（特殊种类在两读法下均为 `.undetermined` 待核配套规定；非清单普通内水在普遍读法下为 `.negated`、在限缩读法下因本条不要求配置而为 `.established`）。 -/
@[legal_model] structure Art30DualReadingEvaluation where
  universalRequiresPath : Bool
  scopedRequiresPath : Bool
  hasTextualManagementPath : Bool
  directAuthorityNamedInArt30 : FactStatus
  universalManagementPathSatisfied : Bool
  scopedManagementPathSatisfied : Bool
  universalDirectAuthorityMet : FactStatus
  scopedDirectAuthorityMet : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art30DualReadingsModel : LegalModel (QuotaWaterClass → Art30DualReadingEvaluation) :=
  ⟨{ source := art30AuthorityModel.reading.source
     supporting := art30AuthorityModel.reading.supporting
     methods := [.literal, .systematic, .purposive]
     conclusion := "严格区分“存在条内管理路径”与“条内直接写明总量确定主体”：海洋管辖海域与国家确定重要江河湖泊两项均满足且两读法无分歧；特殊种类渔业资源存在第4款转致管理路径（管理路径满足），但其总量确定主体须核国务院渔业渔政主管部门配套规定（`directAuthorityNamedInArt30 = .undetermined`，两读法均不误判为条内直接明确或无授权）；仅非国家确定之其他内水（如普通水库）在适用要求、条内管理路径满足性与直接总量确定主体口径上均严格分歧。"
     scopeNote := "仅衡量第30条本条条文配置与两竞争读法之比对；第4款转致不推定无授权，普通内水条内未列亦不直接断言全法体系无授权，两竞争读法与配套规范衔接均交由法学复核。" },
   fun w =>
     let uReq := true
     let sReq := art30ListedQuotaClasses.expected.contains w
     let path := art30AuthorityModel.expected w
     let hasPath := match path with
       | .directQuotaAuthority _ => true
       | .delegatedToCompanionRules => true
       | .unlistedInArt30 => false
     let directNamed : FactStatus := match path with
       | .directQuotaAuthority _ => .established
       | .delegatedToCompanionRules => .undetermined
       | .unlistedInArt30 => .negated
     { universalRequiresPath := uReq
       scopedRequiresPath := sReq
       hasTextualManagementPath := hasPath
       directAuthorityNamedInArt30 := directNamed
       universalManagementPathSatisfied := !uReq || hasPath
       scopedManagementPathSatisfied := !sReq || hasPath
       universalDirectAuthorityMet := if !uReq then .established else directNamed
       scopedDirectAuthorityMet := if !sReq then .established else directNamed }⟩

/-- 反隐藏条内路径/主体分离与全分类精确分歧域定理（对应全国审计线索 `6ffb54ecead4`）：
1. 全部四类 `QuotaWaterClass` 的第30条管理路径精确三分：海洋与国家确定重要江河湖泊指向第2款直接总量确定机关，特殊种类指向第4款转致配套规定（`delegatedToCompanionRules`，与直接确定机关严格分离），普通内水为条内未列（`unlistedInArt30`）；
2. 对全部类别 `w : QuotaWaterClass`，全称锁定八项输出字段，并显式复验普通海域、国家确定重要湖泊、特殊种类资源与非清单普通水库四分支：
   - 普通海域与重要湖泊：条内管理路径与直接总量确定主体均成立；
   - 特殊种类资源：条内存在第4款管理路径（`true`），但 `directAuthorityNamedInArt30` 及两读法直接主体状态均为 `.undetermined`（待核配套规定，既不等于 `.established` 亦不从转致推定 `.negated`）；
   - 普通水库（`otherInlandWater`）：普遍读法与限缩读法在适用要求、条内路径满足性与直接主体状态上均分歧；
3. 对全部类别全称证成两读法在全部三项比较维度上的精确分歧域均充要等价于 `w = .otherInlandWater`，并给出对应非空真 `Interpretation.DisagreeOn`。 -/
theorem art30_other_inland_water_authority_gap_and_divergence :
    art2ScopeModel.expected (some .inlandWaters) .established = .established ∧
    art30AuthorityModel.expected .marineJurisdictionalWaters =
      .directQuotaAuthority .stateCouncilFisheriesDeptApprovedByCabinet ∧
    art30AuthorityModel.expected .nationalImportantRiverOrLake =
      .directQuotaAuthority .relevantProvincialGovernments ∧
    art30AuthorityModel.expected .specialSpeciesResource = .delegatedToCompanionRules ∧
    art30AuthorityModel.expected .otherInlandWater = .unlistedInArt30 ∧
    (∀ w : QuotaWaterClass,
      (art30DualReadingsModel.expected w).universalRequiresPath = true ∧
      (art30DualReadingsModel.expected w).scopedRequiresPath = (w != .otherInlandWater) ∧
      (art30DualReadingsModel.expected w).hasTextualManagementPath = (w != .otherInlandWater) ∧
      (art30DualReadingsModel.expected w).directAuthorityNamedInArt30 =
        (match w with
         | .marineJurisdictionalWaters | .nationalImportantRiverOrLake => .established
         | .specialSpeciesResource => .undetermined
         | .otherInlandWater => .negated) ∧
      (art30DualReadingsModel.expected w).universalManagementPathSatisfied = (w != .otherInlandWater) ∧
      (art30DualReadingsModel.expected w).scopedManagementPathSatisfied = true ∧
      (art30DualReadingsModel.expected w).universalDirectAuthorityMet =
        (match w with
         | .marineJurisdictionalWaters | .nationalImportantRiverOrLake => .established
         | .specialSpeciesResource => .undetermined
         | .otherInlandWater => .negated) ∧
      (art30DualReadingsModel.expected w).scopedDirectAuthorityMet =
        (match w with
         | .specialSpeciesResource => .undetermined
         | _ => .established)) ∧
    (art30DualReadingsModel.expected .marineJurisdictionalWaters =
      ⟨true, true, true, .established, true, true, .established, .established⟩) ∧
    (art30DualReadingsModel.expected .nationalImportantRiverOrLake =
      ⟨true, true, true, .established, true, true, .established, .established⟩) ∧
    (art30DualReadingsModel.expected .specialSpeciesResource =
      ⟨true, true, true, .undetermined, true, true, .undetermined, .undetermined⟩) ∧
    (art30DualReadingsModel.expected .otherInlandWater =
      ⟨true, false, false, .negated, false, true, .negated, .established⟩) ∧
    (∀ w : QuotaWaterClass,
      ((art30DualReadingsModel.expected w).universalRequiresPath ≠
       (art30DualReadingsModel.expected w).scopedRequiresPath) ↔ w = .otherInlandWater) ∧
    (∀ w : QuotaWaterClass,
      ((art30DualReadingsModel.expected w).universalManagementPathSatisfied ≠
       (art30DualReadingsModel.expected w).scopedManagementPathSatisfied) ↔ w = .otherInlandWater) ∧
    (∀ w : QuotaWaterClass,
      ((art30DualReadingsModel.expected w).universalDirectAuthorityMet ≠
       (art30DualReadingsModel.expected w).scopedDirectAuthorityMet) ↔ w = .otherInlandWater) ∧
    Interpretation.DisagreeOn (fun _ : QuotaWaterClass => True)
      (fun w => (art30DualReadingsModel.expected w).universalRequiresPath = true)
      (fun w => (art30DualReadingsModel.expected w).scopedRequiresPath = true) ∧
    Interpretation.DisagreeOn (fun _ : QuotaWaterClass => True)
      (fun w => (art30DualReadingsModel.expected w).universalManagementPathSatisfied = true)
      (fun w => (art30DualReadingsModel.expected w).scopedManagementPathSatisfied = true) ∧
    Interpretation.DisagreeOn (fun _ : QuotaWaterClass => True)
      (fun w => (art30DualReadingsModel.expected w).universalDirectAuthorityMet = .established)
      (fun w => (art30DualReadingsModel.expected w).scopedDirectAuthorityMet = .established) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w; cases w <;> decide
  · intro w; cases w <;> decide
  · intro w; cases w <;> decide
  · intro w; cases w <;> decide
  · refine ⟨.otherInlandWater, trivial, Or.inl ⟨rfl, by decide⟩⟩
  · refine ⟨.otherInlandWater, trivial, Or.inr ⟨rfl, by decide⟩⟩
  · refine ⟨.otherInlandWater, trivial, Or.inr ⟨rfl, by decide⟩⟩

/-- 跨省国家确定重要江河、湖泊捕捞限额总量协商输入（单位：精确吨或千克整数）。 -/
@[legal_model] structure CrossProvincialQuotaProposal where
  provinceAQuota : Nat
  provinceBQuota : Nat
  deriving DecidableEq, Repr

/-- 第30条第2款跨省协商读法（共同确定）：仅当两省达成一致（`provinceAQuota = provinceBQuota`）时产生唯一总限额；协商不成因条文未设裁决机关而返回 `none`（死锁）。 -/
@[legal_model] def art30JointNegotiationResult (p : CrossProvincialQuotaProposal) : Option Nat :=
  if p.provinceAQuota = p.provinceBQuota then some p.provinceAQuota else none

/-- 第30条第2款单方确定读法：若各省各自确定，则在主张不同时产生两个互相冲突的总限额。 -/
@[legal_model] def art30UnilateralTotals (p : CrossProvincialQuotaProposal) : Nat × Nat :=
  (p.provinceAQuota, p.provinceBQuota)

@[legal_model] def art30CrossProvinceJointModel :
    LegalModel (CrossProvincialQuotaProposal → Option Nat) :=
  ⟨{ source := art30ListedQuotaClasses.reading.source
     methods := [.literal, .systematic]
     conclusion := "第30条第2款“由有关省、自治区、直辖市人民政府确定或者协商确定”未设协商不成时的上级裁决机关；在要求共同协商唯一总限额的读法下，两省方案不一致即产生制度死锁。"
     scopeNote := "对应全国审计线索 32fa566d7b56；实务行政协调或国务院渔业渔政主管部门介入机制留待法学复核。" },
   art30JointNegotiationResult⟩

@[legal_model] def art30CrossProvinceUnilateralModel :
    LegalModel (CrossProvincialQuotaProposal → Nat × Nat) :=
  ⟨{ source := art30ListedQuotaClasses.reading.source
     methods := [.literal]
     conclusion := "若将“确定或者协商确定”读作各省可分别单方确定，则在两省主张不同时会同时产生两个不相等的总限额，破坏流域总可捕捞量唯一性。"
     scopeNote := "与共同协商读法形成两难困境对照。" },
   art30UnilateralTotals⟩

/-- 反隐藏死锁与体系对照定理二（对应全国审计线索 `32fa566d7b56`）：
1. 跨省重要河流A省主张100吨、B省主张200吨协商不成时：共同协商读法无解（`none`），单方确定读法出现双限额冲突（`100 ≠ 200`）；两省一致（如均为100吨或任意 `q`）时共同协商读法返回 `some q`；
2. 对任意 `qA ≠ qB` 均成立死锁与冲突，全称锁定相等与不等全部两分支；
3. 同一部《渔业法》第7条第3款在跨行政区域内陆渔业管理协商不成时明确给出 `.superiorFisheriesDeptFallback`（上一级渔业渔政主管部门）兜底，证明第30条第2款存在显著体系缺位（本条未设裁决机关，不等同于整个法律体系完全无行政协调机制）。 -/
theorem art30_cross_provincial_deadlock_and_art7_contrast (qA qB : Nat) (hNe : qA ≠ qB) :
    art30CrossProvinceJointModel.expected ⟨100, 200⟩ = none ∧
    art30CrossProvinceJointModel.expected ⟨100, 100⟩ = some 100 ∧
    (∀ q : Nat, art30CrossProvinceJointModel.expected ⟨q, q⟩ = some q) ∧
    (∀ p : CrossProvincialQuotaProposal,
      art30CrossProvinceJointModel.expected p =
        if p.provinceAQuota = p.provinceBQuota then some p.provinceAQuota else none) ∧
    art30CrossProvinceJointModel.expected ⟨qA, qB⟩ = none ∧
    (art30CrossProvinceUnilateralModel.expected ⟨qA, qB⟩).1 ≠
      (art30CrossProvinceUnilateralModel.expected ⟨qA, qB⟩).2 ∧
    art7Model.expected ⟨false, false, true, false⟩ = .superiorFisheriesDeptFallback := by
  refine ⟨rfl, rfl, fun q => by simp [art30CrossProvinceJointModel, art30JointNegotiationResult],
    fun p => rfl, ?_, hNe, rfl⟩
  simp [art30CrossProvinceJointModel, art30JointNegotiationResult, hNe]

/-- 第30条第3款：超额核减次年捕捞限额指标（精确整数，超额部分从次年基准指标中扣减，截断至0）。 -/
@[legal_model] def art30NextYearAdjustedQuota (nextBaseQuota prevActualCatch prevQuota : Nat) : Nat :=
  let excess := prevActualCatch - prevQuota
  nextBaseQuota - excess

@[legal_model] def art30DeductionModel : LegalModel (Nat → Nat → Nat → Nat) :=
  ⟨{ source := .inEdition ⟨"cn_07_004", "2026-05-01"⟩ (.ordinary 30) "3"
        "省级以上人民政府渔业渔政主管部门应当加强对捕捞限额制度实施情况的监督检查，对超过上级下达的捕捞限额指标的，应当在其次年捕捞限额指标中予以核减。"
     methods := [.literal]
     conclusion := "上年实际捕捞量超过上级下达指标时，超出量在次年指标中予以核减；未超额时次年指标不核减；超额大于等于次年基准指标时截零。"
     scopeNote := "按等量超额核减并截零属于本模型设定的算术假设（条文仅言“予以核减”，未写明具体核减比例或跨年结转）。"
     assumptions := ["采用 1:1 等量超额核减并截断至 0 的算术假设。"] },
   art30NextYearAdjustedQuota⟩

theorem art30_deduction_exact (base actual quota : Nat) :
    (actual ≤ quota → art30DeductionModel.expected base actual quota = base) ∧
    (quota < actual → actual - quota ≤ base →
      art30DeductionModel.expected base actual quota + (actual - quota) = base) ∧
    (quota < actual → base ≤ actual - quota →
      art30DeductionModel.expected base actual quota = 0) ∧
    art30DeductionModel.expected 5 12 10 = 3 ∧
    art30DeductionModel.expected 5 16 10 = 0 := by
  refine ⟨?_, ?_, ?_, rfl, rfl⟩
  · intro h; simp only [art30DeductionModel, art30NextYearAdjustedQuota]; omega
  · intro h1 h2; simp only [art30DeductionModel, art30NextYearAdjustedQuota]; omega
  · intro h1 h2; simp only [art30DeductionModel, art30NextYearAdjustedQuota]; omega

/-! ## 第二部分：第45条第3—4款幼鱼比例授权指向对照（对应线索 `10ebf933f47e`） -/

/-- 第45条第3款与第4款涉及的五项技术规则项（前四项明列于第3款授权清单，第五项“幼鱼比例”仅见于第4款而未列入第3款）。 -/
@[legal_model, legal_non_action] inductive Art45RuleItem where
  | bannedMethods
  | bannedGearCatalog
  | minMeshSize
  | recommendedGearCatalog
  | juvenileFishRatio
  deriving DecidableEq, Repr

attribute [legal_auxiliary "第45条第4款规定但未列入第45条第3款授权制定清单的幼鱼比例项，用于证成第45条授权不对称边界"] Art45RuleItem.juvenileFishRatio

@[legal_model] def art45p3DelegatedItems : LegalModel (List Art45RuleItem) :=
  ⟨{ source := .inEdition ⟨"cn_07_004", "2026-05-01"⟩ (.ordinary 45) "3"
        "禁止使用的捕捞方法、禁用渔具目录、最小网目尺寸和推荐渔具目录，由国务院渔业渔政主管部门或者省、自治区、直辖市人民政府渔业渔政主管部门规定，并及时调整。"
     supporting :=
       [⟨.inEdition ⟨"cn_07_004", "2026-05-01"⟩ (.ordinary 45) "4"
          "捕捞的渔获物中幼鱼不得超过规定的比例。",
          .relatedProvision, "第45条第4款幼鱼比例限制。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第45条第3款明确授权国务院或省级渔业渔政主管部门制定并调整四项技术标准，但未将第4款“幼鱼不得超过规定的比例”列入该授权清单。"
     scopeNote := "仅忠实证成第45条第3款与第4款在《渔业法》本法正文中的授权列举不对称（对应全国审计线索 10ebf933f47e）；配套农业农村部公告与地方实施办法之填补留待法学复核。" },
   [.bannedMethods, .bannedGearCatalog, .minMeshSize, .recommendedGearCatalog]⟩

@[legal_model] def art45p3ItemMapping : LegalModel.EnumerationMapping art45p3DelegatedItems where
  entries :=
    [("禁止使用的捕捞方法", [.bannedMethods]),
     ("禁用渔具目录", [.bannedGearCatalog]),
     ("最小网目尺寸", [.minMeshSize]),
     ("推荐渔具目录", [.recommendedGearCatalog])]

@[legal_model] def art45DelegationCheckModel : LegalModel (Art45RuleItem → Bool) :=
  ⟨{ source := art45p3DelegatedItems.reading.source
     supporting := art45p3DelegatedItems.reading.supporting
     methods := [.literal]
     conclusion := "检验某项第45条技术规范是否具有第45条第3款明文制定主体授权。"
     scopeNote := "不否定地方实施办法或部门规章另行规定幼鱼比例的实务效力。" },
   fun item => art45p3DelegatedItems.expected.contains item⟩

theorem art45_juvenile_ratio_omitted_from_p3_delegation :
    art45DelegationCheckModel.expected .bannedMethods = true ∧
    art45DelegationCheckModel.expected .bannedGearCatalog = true ∧
    art45DelegationCheckModel.expected .minMeshSize = true ∧
    art45DelegationCheckModel.expected .recommendedGearCatalog = true ∧
    art45DelegationCheckModel.expected .juvenileFishRatio = false := by
  decide

/-! ## 第三部分：三无船舶、渔港管理与远洋渔业（第37—39条） -/

/-- 第37条第2款明列禁止为三无船舶提供的三类补给服务与六类非法渔获物流转行为。 -/
@[legal_model, legal_non_action] inductive ThreeNoFacilitation where
  | supplyFuel
  | supplyWater
  | supplyIce
  | contractFreeze
  | transship
  | transport
  | purchase
  | process
  | sell
  deriving DecidableEq, Repr

@[legal_model] def art37Facilitations : LegalModel (List ThreeNoFacilitation) :=
  ⟨{ source := art30ListedQuotaClasses.reading.source.atPosition (.ordinary 37) "2"
        "对前款规定的船舶，任何单位和个人不得为其提供供油、供水、供冰等服务，不得代冻、转载、运输、收购、加工、销售其非法捕捞的渔获物。"
     supporting :=
       [⟨art30ListedQuotaClasses.reading.source.atPosition (.ordinary 37) "1"
          "禁止无船名船号、无渔业船舶证书、无船籍港的船舶从事捕捞作业。",
          .relatedProvision, "第37条第1款三无船舶定义与禁捕。"⟩]
     methods := [.literal]
     conclusion := "对无船名船号、无渔业船舶证书、无船籍港的船舶，禁止捕捞作业并禁止九类明列补给与渔获物流转行为。"
     scopeNote := "对应罚则见第72条第1款与第73条第2项（后者另要求“明知”要件）。" },
   [.supplyFuel, .supplyWater, .supplyIce, .contractFreeze, .transship, .transport, .purchase, .process, .sell]⟩

@[legal_model] def art37FacilitationMapping : LegalModel.EnumerationMapping art37Facilitations where
  entries :=
    [("供油", [.supplyFuel]),
     ("供水", [.supplyWater]),
     ("供冰", [.supplyIce]),
     ("代冻", [.contractFreeze]),
     ("转载", [.transship]),
     ("运输", [.transport]),
     ("收购", [.purchase]),
     ("加工", [.process]),
     ("销售", [.sell])]

/-- 第37条三无船舶严格三要件合取判定（无船名船号 ∧ 无渔业船舶证书 ∧ 无船籍港）。 -/
@[legal_model] def isThreeNoVessel (noNameNumber noVesselCert noHomePort : FactStatus) : FactStatus :=
  FactStatus.all [noNameNumber, noVesselCert, noHomePort]

@[legal_model] def art37Model :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Option ThreeNoFacilitation →
      FactStatus × FactStatus) :=
  ⟨{ source := art30ListedQuotaClasses.reading.source.atPosition (.ordinary 37) "1"
        "禁止无船名船号、无渔业船舶证书、无船籍港的船舶从事捕捞作业。"
     supporting := [⟨art37Facilitations.reading.source, .relatedProvision, "第37条第2款辅助与渔获物流转禁令。"⟩]
     methods := [.literal]
     conclusion := "仅同时欠缺船名船号、渔业船舶证书和船籍港三项标识的船舶构成第37条三无船舶；首项核禁止捕捞触发，次项核明列九类服务/流转禁令触发。"
     scopeNote := "仅缺一证或二证的船舶不直接落入第37条/第72条第1款三无船舶条款，可另依第69条或第74条核处；第2款转载、运输、收购、加工、销售渔获物行为以涉案渔获物源自该三无船舶非法捕捞为外部核定前提。"
     externalFacts := ["无船名船号、无渔业船舶证书、无船籍港三项事实、是否捕捞、是否实施九类服务或针对该三无船舶非法渔获物的流转行为。"] },
   fun noName noCert noPort fishing facilitation =>
     let threeNo := isThreeNoVessel noName noCert noPort
     let facHit := match facilitation with | some _ => .established | none => .negated
     (threeNo.and fishing, threeNo.and facHit)⟩

theorem art37_three_no_conjunctive_iff (n c p f : FactStatus) (fac : Option ThreeNoFacilitation) :
    ((art37Model.expected n c p f fac).1 = .established ↔
      n = .established ∧ c = .established ∧ p = .established ∧ f = .established) ∧
    ((art37Model.expected n c p f fac).2 = .established ↔
      n = .established ∧ c = .established ∧ p = .established ∧ fac.isSome = true) ∧
    (art37Model.expected n c p f none).2 = .negated := by
  refine ⟨?_, ?_, ?_⟩
  · change (FactStatus.all [n, c, p]).and f = .established ↔ _
    simp only [FactStatus.all, FactStatus.and_eq_established_iff, and_true, and_assoc]
  · cases fac with
    | none =>
      have hne : (FactStatus.all [n, c, p]).and .negated = .negated := by
        cases FactStatus.all [n, c, p] <;> rfl
      simp [art37Model, isThreeNoVessel, hne]
    | some _ =>
      change (FactStatus.all [n, c, p]).and .established = .established ↔ _
      simp only [FactStatus.all, FactStatus.and_eq_established_iff, and_true, Option.isSome_some]
  · change (FactStatus.all [n, c, p]).and .negated = .negated
    cases FactStatus.all [n, c, p] <;> rfl

/-- 第38条：渔港建设规划与改变渔港性质、功能、范围征求渔业渔政主管部门意见义务。 -/
@[legal_model, legal_non_action] inductive PortAlterationKind where
  | nature
  | function
  | scope
  deriving DecidableEq, Repr

@[legal_model] def art38PortAlterations : LegalModel (List PortAlterationKind) :=
  ⟨{ source := art30ListedQuotaClasses.reading.source.atPosition (.ordinary 38) "3"
        "改变渔港性质、功能和范围的，应当征求有关渔业渔政主管部门的意见。"
     supporting :=
       [⟨art30ListedQuotaClasses.reading.source.atPosition (.ordinary 38) "1"
          "渔港建设应当符合国家统一规划，实行谁投资谁受益的原则。",
          .relatedProvision, "第38条第1款渔港规划原则。"⟩,
        ⟨art30ListedQuotaClasses.reading.source.atPosition (.ordinary 38) "4"
          "渔港所有者、经营者应当加强渔港建设和维护，遵守渔港管理章程，做好安全生产、生态环境保护等工作，提供停泊补给、应急避险等渔港服务。",
          .relatedProvision, "第38条第4款渔港所有者与经营者义务。"⟩]
     methods := [.literal]
     conclusion := "改变渔港性质、功能、范围任一项，均须征求有关渔业渔政主管部门意见。"
     scopeNote := "仅核第38条第3款法定征求意见程序。" },
   [.nature, .function, .scope]⟩

@[legal_model] def art38AlterationMapping : LegalModel.EnumerationMapping art38PortAlterations where
  entries := [("性质", [.nature]), ("功能", [.function]), ("范围", [.scope])]

@[legal_model] def art38Model : LegalModel ((PortAlterationKind → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ source := art38PortAlterations.reading.source
     supporting := art38PortAlterations.reading.supporting
     methods := [.literal]
     conclusion := "凡改变渔港性质、功能或范围任一项，均须已征求有关渔业渔政主管部门意见方符合第38条第3款。"
     scopeNote := "未改变三项特征时不触发本款义务。"
     externalFacts := ["是否改变渔港性质、功能、范围，以及是否征求有关渔业渔政主管部门意见。"] },
   fun altered consulted =>
     (((altered .nature).or (altered .function)).or (altered .scope)).not.or consulted⟩

theorem art38_port_consultation_iff (a : PortAlterationKind → FactStatus) (c : FactStatus)
    (h : a .nature = .established ∨ a .function = .established ∨ a .scope = .established) :
    art38Model.expected a c = .established ↔ c = .established := by
  change (((a .nature).or (a .function)).or (a .scope)).not.or c = .established ↔ _
  rcases h with h1 | h2 | h3
  · rw [h1]; cases a .function <;> cases a .scope <;> cases c <;> decide
  · rw [h2]; cases a .nature <;> cases a .scope <;> cases c <;> decide
  · rw [h3]; cases a .nature <;> cases a .function <;> cases c <;> decide

/-- 第39条：鼓励扶持远洋渔业可持续发展与邻国协作。 -/
@[legal_model] def art39DistantWaterModel : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art30ListedQuotaClasses.reading.source.atPosition (.ordinary 39) "1"
        "国家采取措施鼓励、扶持远洋渔业的可持续发展，加强与周边邻国渔业协作，共同养护渔业资源。"
     methods := [.literal]
     conclusion := "远洋渔业扶持与周边邻国协作均以可持续发展和共同养护渔业资源为前提。"
     scopeNote := "公海及他国管辖海域捕捞仍须逐项满足第32条第3—4款许可要求。"
     externalFacts := ["是否远洋渔业或邻国协作活动、是否符合可持续发展与养护要求。"] },
   fun distantOrNeighbor sustainableConservation => distantOrNeighbor.and sustainableConservation⟩

theorem art39_distant_water_iff (d s : FactStatus) :
    art39DistantWaterModel.expected d s = .established ↔ d = .established ∧ s = .established :=
  FactStatus.and_eq_established_iff d s

/-! ## 第四部分：渔业资源保护、水产种质资源与工程环保（第40—43、46—52条） -/

/-- 第40条：重要渔业水域划定层级（海洋 vs 其他）与涉重要渔业水域规划环评专题要求。 -/
@[legal_model] def art40ImportantWatersModel :
    LegalModel (Bool → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := art30ListedQuotaClasses.reading.source.atPosition (.ordinary 40) "1"
        "国家加强重要渔业水域保护。海洋重要渔业水域由国务院渔业渔政主管部门征求国务院交通运输、自然资源、生态环境等部门意见后划定并公布；其他重要渔业水域由省、自治区、直辖市人民政府渔业渔政主管部门征求同级水行政、交通运输、自然资源、生态环境等部门意见后划定并公布。"
     supporting :=
       [⟨art30ListedQuotaClasses.reading.source.atPosition (.ordinary 40) "2"
          "编制规划涉及重要渔业水域的，在开展生态环境影响评价时，应当将对渔业资源的影响作为专题内容，并征求同级渔业渔政主管部门意见。",
          .relatedProvision, "第40条第2款规划环评专题内容与同级渔业主管部门征求意见。"⟩]
     methods := [.literal, .systematic]
     conclusion := "首项核海洋重要渔业水域（国务院渔业部门牵头征求意见划定公布）与其他重要渔业水域（省级渔业部门牵头征求意见划定公布）划定程序；次项核涉重要渔业水域规划环评须设渔业资源影响专题并征求同级渔业主管部门意见。"
     scopeNote := "仅核第40条两款程序要件。"
     externalFacts := ["是否海洋水域、划定机关是否相应层级并征求相关部门意见公布、规划是否涉及重要渔业水域、环评是否设专题并征求同级渔业意见。"] },
   fun isMarine designatedByProperTierWithConsult involvesImportant eiaHasFisheryTopic consultedSameLevel =>
     (if isMarine then designatedByProperTierWithConsult else designatedByProperTierWithConsult,
      involvesImportant.not.or (eiaHasFisheryTopic.and consultedSameLevel))⟩

theorem art40_plan_eia_iff (d t c : FactStatus) (isM : Bool) :
    (art40ImportantWatersModel.expected isM d .established t c).2 = .established ↔
      t = .established ∧ c = .established := by
  change FactStatus.established.not.or (t.and c) = .established ↔ _
  cases t <;> cases c <;> decide

/-- 第41条：水产种质资源保护区三项禁止（未经省级以上批准捕捞、非法占用或破坏、新建或扩建排污口）。 -/
@[legal_model] def art41ReserveModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art30ListedQuotaClasses.reading.source.atPosition (.ordinary 41) "2"
        "未经省级以上人民政府渔业渔政主管部门批准，任何单位和个人不得在水产种质资源保护区内从事捕捞活动。"
     supporting :=
       [⟨art30ListedQuotaClasses.reading.source.atPosition (.ordinary 41) "3"
          "禁止非法占用或者破坏水产种质资源保护区。",
          .relatedProvision, "第41条第3款禁止非法占用或破坏。"⟩,
        ⟨art30ListedQuotaClasses.reading.source.atPosition (.ordinary 41) "4"
          "禁止在水产种质资源保护区内新建、扩建排污口。",
          .relatedProvision, "第41条第4款禁止新建或扩建排污口。"⟩]
     methods := [.literal]
     conclusion := "在水产种质资源保护区内，未经省级以上渔业渔政主管部门批准捕捞、非法占用破坏保护区、或新建扩建排污口，任一成立即触发第41条禁令。"
     scopeNote := "未经批准捕捞由第76条第1款处罚，新建扩建排污口由第80条转致环保法处罚。"
     externalFacts := ["是否在保护区内、是否未经省级以上批准捕捞、是否非法占用破坏、是否新建或扩建排污口。"] },
   fun inReserve fishingWithoutProvApproval illegalOccupyOrDestroy newOrExpandedOutfall =>
     inReserve.and ((fishingWithoutProvApproval.or illegalOccupyOrDestroy).or newOrExpandedOutfall)⟩

theorem art41_reserve_ban_iff (r f o out : FactStatus) :
    art41ReserveModel.expected r f o out = .established ↔
      r = .established ∧ (f = .established ∨ o = .established ∨ out = .established) := by
  change r.and ((f.or o).or out) = .established ↔ _
  cases r <;> cases f <;> cases o <;> cases out <;> decide

/-- 第42条：水产种质资源国际科研合作三要件，以及进出口审批 + 首次进口生物安全风险评估。 -/
@[legal_model] structure Art42GermplasmFacts where
  isIntlResearchCoop : FactStatus
  coopApproved : FactStatus
  chineseSubstantiveWholeProcess : FactStatus
  lawfulBenefitSharing : FactStatus
  isImportOrExport : FactStatus
  provincialPlusImportExportApproval : FactStatus
  isFirstTimeImport : FactStatus
  stateCouncilBiosafetyAssessment : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art42Model : LegalModel (Art42GermplasmFacts → FactStatus × FactStatus) :=
  ⟨{ source := art30ListedQuotaClasses.reading.source.atPosition (.ordinary 42) "3"
        "水产种质资源的进口、出口由省级以上人民政府渔业渔政主管部门审批。对首次进口的水产种质资源，国务院渔业渔政主管部门应当组织进行生物安全风险评估，有效防范和化解生物安全风险。"
     supporting :=
       [⟨art30ListedQuotaClasses.reading.source.atPosition (.ordinary 42) "2"
          "国家对水产种质资源享有主权。利用我国水产种质资源开展国际科学研究合作，应当依法取得批准，保证中方单位及其研究人员全过程、实质性地参与研究，依法分享相关权益。",
          .relatedProvision, "第42条第2款国际科研合作三项法定要件。"⟩]
     methods := [.literal, .systematic]
     conclusion := "国际科研合作须同时取得批准、保障中方全过程实质参与及依法分享权益；进出口须经省级以上渔业渔政主管部门审批，首次进口还须由国务院渔业渔政主管部门组织生物安全风险评估。"
     scopeNote := "未经批准进出口触发第76条第2款5万—50万元罚款。"
     externalFacts := ["国际科研合作三项要件事实、进出口审批事实、是否首次进口及国务院部门生物安全评估事实。"] },
   fun f =>
     (f.isIntlResearchCoop.not.or
        (FactStatus.all [f.coopApproved, f.chineseSubstantiveWholeProcess, f.lawfulBenefitSharing]),
      f.isImportOrExport.not.or
        (f.provincialPlusImportExportApproval.and
          (f.isFirstTimeImport.not.or f.stateCouncilBiosafetyAssessment)))⟩

theorem art42_first_time_import_requires_biosafety (f : Art42GermplasmFacts) :
    ((art42Model.expected f).1 = .established ↔
      f.isIntlResearchCoop = .negated ∨
      (f.coopApproved = .established ∧ f.chineseSubstantiveWholeProcess = .established ∧
       f.lawfulBenefitSharing = .established)) ∧
    ((art42Model.expected f).2 = .established ↔
      f.isImportOrExport = .negated ∨
      (f.provincialPlusImportExportApproval = .established ∧
       (f.isFirstTimeImport = .negated ∨ f.stateCouncilBiosafetyAssessment = .established))) ∧
    (art42Model.expected
      ⟨.established, .established, .negated, .established, .negated, .negated, .negated, .negated⟩).1 =
      .negated := by
  rcases f with ⟨ic, app, ch, ben, ie, papp, fi, bio⟩
  refine ⟨?_, ?_, rfl⟩
  · cases ic <;> cases app <;> cases ch <;> cases ben <;>
      simp [art42Model, FactStatus.not, FactStatus.or, FactStatus.all, FactStatus.and]
  · cases ie <;> cases papp <;> cases fi <;> cases bio <;>
      simp [art42Model, FactStatus.not, FactStatus.or, FactStatus.and]

/-- 第43条：增殖放流等四类资源增殖修复措施与渔业资源增殖保护费征收。 -/
@[legal_model, legal_non_action] inductive StockEnhancementMeasure where
  | stockEnhancementRelease
  | marineRanchConstruction
  | artificialReefDeployment
  | kelpOrSeagrassBedPlanting
  deriving DecidableEq, Repr

@[legal_model] def art43Measures : LegalModel (List StockEnhancementMeasure) :=
  ⟨{ source := art30ListedQuotaClasses.reading.source.atPosition (.ordinary 43) "1"
        "县级以上人民政府渔业渔政主管部门应当因地制宜采取增殖放流、建设海洋牧场、投放人工鱼礁、种植海藻场或者海草床等措施，增殖渔业资源，修复渔业水域生态环境。"
     supporting :=
       [⟨art30ListedQuotaClasses.reading.source.atPosition (.ordinary 43) "2"
          "县级以上人民政府渔业渔政主管部门可以向受益的单位和个人征收渔业资源增殖保护费。渔业资源增殖保护费的征收、使用，按照国务院财政、发展改革主管部门有关规定执行。",
          .relatedProvision, "第43条第2款渔业资源增殖保护费征收主体与对象。"⟩]
     methods := [.literal]
     conclusion := "第43条第1款列明增殖放流、建设海洋牧场、投放人工鱼礁、种植海藻场或海草床四类生态增殖修复措施。"
     scopeNote := "征收增殖保护费限于受益单位和个人并须遵照国务院财政、发改规定。" },
   [.stockEnhancementRelease, .marineRanchConstruction, .artificialReefDeployment, .kelpOrSeagrassBedPlanting]⟩

@[legal_model] def art43MeasureMapping : LegalModel.EnumerationMapping art43Measures where
  entries :=
    [("增殖放流", [.stockEnhancementRelease]),
     ("建设海洋牧场", [.marineRanchConstruction]),
     ("投放人工鱼礁", [.artificialReefDeployment]),
     ("种植海藻场或者海草床", [.kelpOrSeagrassBedPlanting])]

@[legal_model] def art43FeeModel : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art30ListedQuotaClasses.reading.source.atPosition (.ordinary 43) "2"
        "县级以上人民政府渔业渔政主管部门可以向受益的单位和个人征收渔业资源增殖保护费。渔业资源增殖保护费的征收、使用，按照国务院财政、发展改革主管部门有关规定执行。"
     methods := [.literal]
     conclusion := "向受益单位和个人征收渔业资源增殖保护费须同时具备县级以上渔业渔政主管部门主体资格、对方系受益者且符合国务院财政发展改革规定。"
     scopeNote := "仅核征收合法性要件。"
     externalFacts := ["征收机关层级、缴纳主体是否受益、是否符合国务院财政发改规定。"] },
   fun countyPlusDept isBeneficiary conformsFiscalRules =>
     FactStatus.all [countyPlusDept, isBeneficiary, conformsFiscalRules]⟩

theorem art43_fee_iff (d b c : FactStatus) :
    art43FeeModel.expected d b c = .established ↔
      d = .established ∧ b = .established ∧ c = .established := by
  change FactStatus.all [d, b, c] = .established ↔ _
  simp only [FactStatus.all, FactStatus.and_eq_established_iff, and_true]

/-- 第46条：禁止捕捞重要经济价值苗种或禁捕怀卵亲本、误捕及时放生及五类特别批准例外。 -/
@[legal_model, legal_non_action] inductive Art46SpecialPurpose where
  | scientificResearch
  | aquaculture
  | damPassageCapture
  | stockEnhancement
  | otherSpecialNeed
  deriving DecidableEq, Repr

@[legal_model] def art46Purposes : LegalModel (List Art46SpecialPurpose) :=
  ⟨{ source := art30ListedQuotaClasses.reading.source.atPosition (.ordinary 46) "1"
        "禁止捕捞有重要经济价值的水生动物苗种或者禁捕的怀卵亲本；捕捞作业时误捕的，应当及时放生；因科学研究、养殖、捕捞过坝、增殖放流或者其他特殊需要确需捕捞的，应当经省级以上人民政府渔业渔政主管部门批准，在指定的区域和时间内，按照限额捕捞。"
     methods := [.literal]
     conclusion := "第46条第1款仅就科学研究、养殖、捕捞过坝、增殖放流或其他特殊需要设经省级以上渔业主管部门批准之特别例外。"
     scopeNote := "未经批准捕捞触发第76条第1款处罚。" },
   [.scientificResearch, .aquaculture, .damPassageCapture, .stockEnhancement, .otherSpecialNeed]⟩

@[legal_model] def art46PurposeMapping : LegalModel.EnumerationMapping art46Purposes where
  entries :=
    [("科学研究", [.scientificResearch]),
     ("养殖", [.aquaculture]),
     ("捕捞过坝", [.damPassageCapture]),
     ("增殖放流", [.stockEnhancement]),
     ("其他特殊需要", [.otherSpecialNeed])]

@[legal_model] structure Art46CaptureFacts where
  isAccidentalCatch : FactStatus
  timelyReleased : FactStatus
  specialPurpose : Option Art46SpecialPurpose
  provincialPlusApproved : FactStatus
  inDesignatedAreaAndTime : FactStatus
  withinApprovedQuota : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art46Model : LegalModel (Art46CaptureFacts → FactStatus) :=
  ⟨{ source := art46Purposes.reading.source
     supporting :=
       [⟨art30ListedQuotaClasses.reading.source.atPosition (.ordinary 46) "2"
          "在水生动物苗种重点产区引水用水时，应当采取措施，保护苗种。",
          .relatedProvision, "第46条第2款引水用水保护苗种义务。"⟩]
     methods := [.literal]
     conclusion := "捕捞重要经济价值苗种或禁捕怀卵亲本，仅在误捕并及时放生，或因法定特别需要经省级以上渔业主管部门批准并在指定区域时间按限额捕捞时合法。"
     scopeNote := "任一批准条件（指定区域时间、限额）欠缺即不满足例外。"
     externalFacts := ["是否误捕及是否及时放生、是否具备特别事由、省级以上批准、指定区域时间与限额遵守情况。"] },
   fun f =>
     let accidentalOk := f.isAccidentalCatch.and f.timelyReleased
     let specialOk := match f.specialPurpose with
       | none => .negated
       | some _ => FactStatus.all [f.provincialPlusApproved, f.inDesignatedAreaAndTime, f.withinApprovedQuota]
     accidentalOk.or specialOk⟩

theorem art46_lawful_capture_iff (f : Art46CaptureFacts) (p : Art46SpecialPurpose)
    (hIntentional : f.isAccidentalCatch = .negated) (hPurp : f.specialPurpose = some p) :
    art46Model.expected f = .established ↔
      f.provincialPlusApproved = .established ∧
      f.inDesignatedAreaAndTime = .established ∧
      f.withinApprovedQuota = .established := by
  change (f.isAccidentalCatch.and f.timelyReleased).or
    (match f.specialPurpose with
     | none => .negated
     | some _ => FactStatus.all [f.provincialPlusApproved, f.inDesignatedAreaAndTime, f.withinApprovedQuota]) = .established ↔ _
  rw [hIntentional, hPurp]
  have h0 (x : FactStatus) : (FactStatus.negated.and f.timelyReleased).or x = x := by
    cases f.timelyReleased <;> cases x <;> rfl
  rw [h0]
  simp only [FactStatus.all, FactStatus.and_eq_established_iff, and_true]

/-- 第46条第1款无特别事由时的误捕与及时放生三态全称定理：
无特别事由（`specialPurpose = none`）时，合法豁免须同时具备误捕与及时放生，缺一不可。 -/
theorem art46_accidental_catch_iff (f : Art46CaptureFacts) (hNoSpecial : f.specialPurpose = none) :
    (art46Model.expected f = .established ↔
      f.isAccidentalCatch = .established ∧ f.timelyReleased = .established) ∧
    (art46Model.expected f = .negated ↔
      f.isAccidentalCatch = .negated ∨ f.timelyReleased = .negated) ∧
    (art46Model.expected f = .undetermined ↔
      ¬ (f.isAccidentalCatch = .established ∧ f.timelyReleased = .established) ∧
      ¬ (f.isAccidentalCatch = .negated ∨ f.timelyReleased = .negated)) := by
  have hEq : art46Model.expected f = f.isAccidentalCatch.and f.timelyReleased := by
    change (f.isAccidentalCatch.and f.timelyReleased).or
      (match f.specialPurpose with
       | none => .negated
       | some _ => FactStatus.all [f.provincialPlusApproved, f.inDesignatedAreaAndTime, f.withinApprovedQuota]) = _
    rw [hNoSpecial]
    cases f.isAccidentalCatch <;> cases f.timelyReleased <;> rfl
  rw [hEq]
  cases f.isAccidentalCatch <;> cases f.timelyReleased <;> decide

/-- 第47条：重要渔业水域水工程环评专题、保护区专题论证报告、征求同级渔业部门意见，以及按批准环评要求分别落实过鱼等保护设施（“三同时”）与其他渔业资源保护措施。 -/
@[legal_model] structure Art47EngineeringFacts where
  inImportantFisheryWaters : FactStatus
  eiaIncludesFisheryImpact : FactStatus
  involvesGermplasmReserve : FactStatus
  hasReserveSpecialReport : FactStatus
  envDeptConsultedFisheries : FactStatus
  eiaRequiresFishProtectionFacilities : FactStatus
  simultaneousDesign : FactStatus
  simultaneousConstruction : FactStatus
  simultaneousOperation : FactStatus
  eiaRequiresOtherProtectionMeasures : FactStatus
  otherProtectionMeasuresImplemented : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art47Model : LegalModel (Art47EngineeringFacts → FactStatus) :=
  ⟨{ source := art30ListedQuotaClasses.reading.source.atPosition (.ordinary 47) "1"
        "在重要渔业水域开展建闸、筑坝、航道建设、港口建设等工程建设，其生态环境影响评价文件应当包括对渔业资源和渔业水域生态环境影响的内容；涉及水产种质资源保护区的，应当就其对渔业资源和渔业水域生态环境的影响编制专题论证报告。生态环境主管部门审查相关生态环境影响评价文件时，应当征求同级渔业渔政主管部门意见。"
     supporting :=
       [⟨art30ListedQuotaClasses.reading.source.atPosition (.ordinary 47) "2"
          "建设单位应当按照经批准的生态环境影响评价文件要求，建造过鱼设施或者采取其他渔业资源保护措施。相关渔业资源保护设施应当与工程建设项目的主体工程同时设计、同时施工、同时投入使用。",
          .relatedProvision, "第47条第2款按批准环评要求落实过鱼设施（“三同时”）或其他渔业资源保护措施。"⟩]
     methods := [.literal, .systematic]
     conclusion := "重要渔业水域建闸筑坝航道港口工程须满足环评含渔业影响、涉保护区编专题论证、环评审查征求同级渔业部门意见，并按经批准的环评文件要求分别落实过鱼等保护设施（仅在要求建造设施时核验与主体工程“同时设计、同时施工、同时投入使用”）及其他渔业资源保护措施。"
     scopeNote := "“三同时”仅适用于经批准环评文件要求建造相关渔业资源保护设施的项目；仅要求采取避开繁殖期施工等非设施保护措施的项目，依其他保护措施落实情况判定，不强制核验设施“三同时”。未落实保护设施或措施的罚则见第79条第2、3款。"
     externalFacts := ["工程是否位于重要渔业水域、环评内容、是否涉及保护区、专题论证报告、部门征求意见、批准环评文件对保护设施及其他保护措施的要求、设施“三同时”及其他措施落实情况。"] },
   fun f =>
     let facilitiesOk :=
       f.eiaRequiresFishProtectionFacilities.not.or
         (FactStatus.all [f.simultaneousDesign, f.simultaneousConstruction, f.simultaneousOperation])
     let otherMeasuresOk :=
       f.eiaRequiresOtherProtectionMeasures.not.or f.otherProtectionMeasuresImplemented
     f.inImportantFisheryWaters.not.or
       (FactStatus.all
         [f.eiaIncludesFisheryImpact,
          f.involvesGermplasmReserve.not.or f.hasReserveSpecialReport,
          f.envDeptConsultedFisheries,
          facilitiesOk,
          otherMeasuresOk])⟩

theorem art47_three_simultaneities_and_reserve_report_iff (f : Art47EngineeringFacts) :
    (art47Model.expected f = .established ↔
      f.inImportantFisheryWaters = .negated ∨
        (f.eiaIncludesFisheryImpact = .established ∧
         (f.involvesGermplasmReserve = .negated ∨ f.hasReserveSpecialReport = .established) ∧
         f.envDeptConsultedFisheries = .established ∧
         (f.eiaRequiresFishProtectionFacilities = .negated ∨
           (f.simultaneousDesign = .established ∧
            f.simultaneousConstruction = .established ∧
            f.simultaneousOperation = .established)) ∧
         (f.eiaRequiresOtherProtectionMeasures = .negated ∨
           f.otherProtectionMeasuresImplemented = .established))) ∧
    (art47Model.expected f = .negated ↔
      f.inImportantFisheryWaters = .established ∧
        (f.eiaIncludesFisheryImpact = .negated ∨
         (f.involvesGermplasmReserve = .established ∧ f.hasReserveSpecialReport = .negated) ∨
         f.envDeptConsultedFisheries = .negated ∨
         (f.eiaRequiresFishProtectionFacilities = .established ∧
           (f.simultaneousDesign = .negated ∨
            f.simultaneousConstruction = .negated ∨
            f.simultaneousOperation = .negated)) ∨
         (f.eiaRequiresOtherProtectionMeasures = .established ∧
           f.otherProtectionMeasuresImplemented = .negated))) := by
  have hImpEst : ∀ p q : FactStatus, p.not.or q = .established ↔ p = .negated ∨ q = .established := by
    intro p q; cases p <;> cases q <;> decide
  have hImpNeg : ∀ p q : FactStatus, p.not.or q = .negated ↔ p = .established ∧ q = .negated := by
    intro p q; cases p <;> cases q <;> decide
  have hAndNeg : ∀ p q : FactStatus, p.and q = .negated ↔ p = .negated ∨ q = .negated := by
    intro p q; cases p <;> cases q <;> decide
  constructor
  · change f.inImportantFisheryWaters.not.or
      (FactStatus.all
        [f.eiaIncludesFisheryImpact,
         f.involvesGermplasmReserve.not.or f.hasReserveSpecialReport,
         f.envDeptConsultedFisheries,
         f.eiaRequiresFishProtectionFacilities.not.or
           (FactStatus.all [f.simultaneousDesign, f.simultaneousConstruction, f.simultaneousOperation]),
         f.eiaRequiresOtherProtectionMeasures.not.or f.otherProtectionMeasuresImplemented]) = .established ↔ _
    simp only [hImpEst, FactStatus.all, FactStatus.and_eq_established_iff, and_true]
  · change f.inImportantFisheryWaters.not.or
      (FactStatus.all
        [f.eiaIncludesFisheryImpact,
         f.involvesGermplasmReserve.not.or f.hasReserveSpecialReport,
         f.envDeptConsultedFisheries,
         f.eiaRequiresFishProtectionFacilities.not.or
           (FactStatus.all [f.simultaneousDesign, f.simultaneousConstruction, f.simultaneousOperation]),
         f.eiaRequiresOtherProtectionMeasures.not.or f.otherProtectionMeasuresImplemented]) = .negated ↔ _
    simp only [hImpNeg, FactStatus.all, hAndNeg, or_false, reduceCtorEq]

/-- 第47条第2款三类批准环评保护路径对照定理：
1. 仅要求非设施其他保护措施（如避开繁殖期施工）时，无需设施“三同时”，已落实为 `.established`、未落实为 `.negated`；
2. 仅要求建造保护设施时，无需其他措施，三同时齐备为 `.established`、任缺一项为 `.negated`；
3. 设施与其他保护措施并存时，两者均落实方为 `.established`，单缺任一路径均为 `.negated`。 -/
theorem art47_protection_regimes_contrasts :
    -- 仅其他保护措施：已落实 vs 未落实（均无设施“三同时”）
    art47Model.expected ⟨.established, .established, .established, .established, .established,
      .negated, .negated, .negated, .negated, .established, .established⟩ = .established ∧
    art47Model.expected ⟨.established, .established, .established, .established, .established,
      .negated, .negated, .negated, .negated, .established, .negated⟩ = .negated ∧
    -- 仅要求保护设施：三同时齐备 vs 缺同步投用（均无其他措施）
    art47Model.expected ⟨.established, .established, .established, .established, .established,
      .established, .established, .established, .established, .negated, .negated⟩ = .established ∧
    art47Model.expected ⟨.established, .established, .established, .established, .established,
      .established, .established, .established, .negated, .negated, .negated⟩ = .negated ∧
    -- 两者并存：齐备 vs 缺其他措施 vs 缺同步施工
    art47Model.expected ⟨.established, .established, .established, .established, .established,
      .established, .established, .established, .established, .established, .established⟩ = .established ∧
    art47Model.expected ⟨.established, .established, .established, .established, .established,
      .established, .established, .established, .established, .established, .negated⟩ = .negated ∧
    art47Model.expected ⟨.established, .established, .established, .established, .established,
      .established, .established, .negated, .established, .established, .established⟩ = .negated :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- 第48条：最低水位线确定与确保防洪供水安全前提下的生态调度。 -/
@[legal_model] def art48EcologicalDispatchModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art30ListedQuotaClasses.reading.source.atPosition (.ordinary 48) "2"
        "水工程的规划、建设、运行、拆除等应当加强渔业资源保护。水工程管理单位应当合理制定调度规程，在确保防洪、供水安全的前提下，开展符合水生生物生长繁育需要的生态调度。"
     supporting :=
       [⟨art30ListedQuotaClasses.reading.source.atPosition (.ordinary 48) "1"
          "对用于渔业并兼有调蓄、灌溉等功能的水体，水行政、渔业渔政等部门应当确定渔业资源保护和渔业生产所需的最低水位线。",
          .relatedProvision, "第48条第1款最低水位线确定职责。"⟩]
     methods := [.literal]
     conclusion := "水工程生态调度以同时确保防洪安全与供水安全为硬性前置条件。"
     scopeNote := "危及防洪或供水安全时不得强行实施生态调度。"
     externalFacts := ["是否确保防洪安全、是否确保供水安全、调度是否符合水生生物生长繁育需要。"] },
   fun floodSafe waterSupplySafe ecoBeneficial =>
     FactStatus.all [floodSafe, waterSupplySafe, ecoBeneficial]⟩

theorem art48_dispatch_iff (fl ws ec : FactStatus) :
    art48EcologicalDispatchModel.expected fl ws ec = .established ↔
      fl = .established ∧ ws = .established ∧ ec = .established := by
  change FactStatus.all [fl, ws, ec] = .established ↔ _
  simp only [FactStatus.all, FactStatus.and_eq_established_iff, and_true]

/-- 第49条：禁止围湖造田，重要水产苗种基地和养殖场所不得围垦。 -/
@[legal_model] def art49ReclamationBanModel : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art30ListedQuotaClasses.reading.source.atPosition (.ordinary 49) "1"
        "禁止围湖造田。重要的水产苗种基地和养殖场所不得围垦。"
     methods := [.literal]
     conclusion := "围湖造田或围垦重要水产苗种基地/养殖场所任一成立即触及第49条绝对禁令。"
     scopeNote := "本条未设例外条款。"
     externalFacts := ["是否围湖造田、是否围垦重要水产苗种基地或养殖场所。"] },
   fun lakeToFarmland reclaimKeyBase => lakeToFarmland.or reclaimKeyBase⟩

theorem art49_reclamation_ban_iff (l b : FactStatus) :
    art49ReclamationBanModel.expected l b = .established ↔ l = .established ∨ b = .established := by
  cases l <;> cases b <;> decide

/-- 第50条：严重影响渔业资源的水下爆破、勘探、采砂、施工等作业事前协商与损失赔偿。 -/
@[legal_model] def art50UnderwaterWorksModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := art30ListedQuotaClasses.reading.source.atPosition (.ordinary 50) "1"
        "进行水下爆破、勘探、采砂、施工等作业，对渔业资源有严重影响的，作业单位应当事先同县级以上地方人民政府渔业渔政主管部门协商，采取措施，防止或者减少对渔业资源的损害；造成渔业资源损失的，依法给予赔偿。"
     methods := [.literal]
     conclusion := "首项核有严重影响的水下作业是否履行事前协商与减损措施义务；次项核造成渔业资源损失时的赔偿义务（不因事前协商免除赔偿）。"
     scopeNote := "仅核第50条程序与民事赔偿触发。"
     externalFacts := ["作业是否对渔业资源有严重影响、是否事先同县级以上地方渔业主管部门协商、是否采取减损措施、是否造成渔业资源损失。"] },
   fun seriousImpact priorConsulted mitigated causedLoss =>
     (seriousImpact.not.or (priorConsulted.and mitigated), causedLoss)⟩

theorem art50_underwater_works_iff (p m l : FactStatus) :
    ((art50UnderwaterWorksModel.expected .established p m l).1 = .established ↔
      p = .established ∧ m = .established) ∧
    ((art50UnderwaterWorksModel.expected .established p m l).2 = .established ↔
      l = .established) := by
  constructor
  · change FactStatus.established.not.or (p.and m) = .established ↔ _
    cases p <;> cases m <;> decide
  · exact Iff.rfl

/-- 第51条第2款：禁止向开放水域投放水生外来种、杂交种等不符合生态要求的水生生物。 -/
@[legal_model] def art51OpenWaterReleaseBanModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art30ListedQuotaClasses.reading.source.atPosition (.ordinary 51) "2"
        "禁止向开放水域投放水生外来种、杂交种等不符合生态要求的水生生物。"
     supporting :=
       [⟨art87OpenWaterModel.reading.source, .relatedProvision, "第87条第5项开放水域定义（含与天然水域连通的人工水域）。"⟩]
     methods := [.literal, .systematic]
     conclusion := "向天然水域或与天然水域连通的人工水域投放不符合生态要求的水生外来种或杂交种即违反第51条第2款（对应第81条处罚）。"
     scopeNote := "封闭非连通人工水域不直接构成第87条第5项开放水域，但仍受第29条养殖备案与防逃逸义务约束。"
     externalFacts := ["是否天然水域、是否与天然水域连通、是否投放外来种/杂交种等不符合生态要求的水生生物。"] },
   fun isNatural connectedToNatural releasedUnfitSpecies =>
     (art87OpenWaterModel.expected isNatural connectedToNatural).and releasedUnfitSpecies⟩

theorem art51_release_ban_iff (n c r : FactStatus) :
    art51OpenWaterReleaseBanModel.expected n c r = .established ↔
      (n = .established ∨ c = .established) ∧ r = .established := by
  change (n.or c).and r = .established ↔ _
  cases n <;> cases c <;> cases r <;> decide

/-- 第52条：珍贵濒危水生野生动物禁捕杀伤害，以及误捕后及时救护处置并报告渔业渔政主管部门义务。 -/
@[legal_model] def art52WildlifeModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := art30ListedQuotaClasses.reading.source.atPosition (.ordinary 52) "2"
        "捕捞活动中误捕珍贵、濒危水生野生动物的，应当及时采取救护、处置措施，并报告渔业渔政主管部门。"
     supporting :=
       [⟨art30ListedQuotaClasses.reading.source.atPosition (.ordinary 52) "1"
          "国家对珍贵、濒危水生野生动物实行重点保护，防止其灭绝。禁止捕杀、伤害国家重点保护的水生野生动物；因科学研究、种群调控、疫源疫病监测或者其他特殊需要确需捕捞的，依照有关野生动物保护等法律、行政法规的规定执行。",
          .relatedProvision, "第52条第1款禁捕杀伤害及野生动物保护法转致例外。"⟩]
     methods := [.literal]
     conclusion := "首项核第1款非经特别法例外之捕杀伤害触发禁止；次项核第2款误捕后须同时完成及时救护处置与报告渔业渔政主管部门两项义务。"
     scopeNote := "仅及时放生/救护而未向渔业渔政主管部门报告仍不符合第52条第2款完整义务。"
     externalFacts := ["是否捕杀伤害且无野生动物保护法许可、是否误捕、是否及时救护处置、是否报告渔业渔政主管部门。"] },
   fun unlawfulHarmOrKill accidentalCatch rescuedAndHandled reportedToDept =>
     (unlawfulHarmOrKill, accidentalCatch.not.or (rescuedAndHandled.and reportedToDept))⟩

theorem art52_accidental_catch_duty_iff (u r rep : FactStatus) :
    (art52WildlifeModel.expected u .established r rep).2 = .established ↔
      r = .established ∧ rep = .established := by
  change FactStatus.established.not.or (r.and rep) = .established ↔ _
  cases r <;> cases rep <;> decide

end CnLaw.Semantics.Ecology.Fisheries.FisheriesQuotaAndCapture
