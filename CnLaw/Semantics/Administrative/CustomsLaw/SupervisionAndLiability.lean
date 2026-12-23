import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Semantics.Administrative.CustomsLaw.Conveyances

/-!
# 《中华人民共和国海关法》第七、八、九章 执法监督、法律责任与附则

版本：`cn_04_010`（2021-04-29 第六次修正并施行，全国人大常委会公报 2021 年第 4 号；
仓库镜像 `法律/海关法`）。

## 模块范围与阅读导航
本模块对《海关法》第七章（第 71–81 条）、第八章（第 82–99 条）与第九章（第 100–102 条）
全部 32 条建立深度多要件形式化模型，并严格证明多项跨条文不对称与多解释分歧定理：
1. **执法监督（第 71–81 条）**：依法履职准则；第 72 条十项工作人员禁止行为（映射共享动作
   词汇）；第 73 条考核不合格禁继续上岗；第 74 条关长交流与层级考核；第 75–76 条监察机关、
   人民检察院与审计机关外部监督分工；第 77–79 条上级变更撤销权、内部监督及审单/查验/放行/
   稽查/调查五岗位分离制约；第 80–81 条控告检举双主体保密与三项法定回避。
2. **走私与违规法律责任（第 82–91 条）与四项核心反例/不对称定理**：
   - **第 82 条 vs 第 84 条罚则严厉度倒挂定理（`art84_vs_art82_mandatory_fine_inversion`）**：
     尚不构成犯罪时，第 82 条第 2 款对走私正犯规定“**可以**并处罚款”（允许零罚款），而
     第 84 条对通谋为走私人提供便利或买卖海关单证的帮助犯规定“**并处**罚款”（必处罚款）；
     跨规范对照《海关行政处罚实施条例》第 10 条（转依第 9 条“可以并处”软化上位法必罚要求）。
   - **第 83 条第 2 款海上准走私“货物/物品”范围不对称定理（`art83p2_dutiable_articles_omission`）**：
     第 83 条第 2 款前段禁限情形涵盖“货物、物品”，后段应税情形原文仅写“货物”而遗漏“物品”
     （对照第 82 条第 1 款第 1 项“依法应当缴纳税款的货物、物品”）。
   - **第 86 条第 2 项 vs 第 16 条事先通知缺口与第 86 条第 7 项 vs 第 14 条第 3 款转港改驶
     范围扩张定理（`art86p2_vs_art16_prior_notice_omission`、`art86p7_vs_art14p3_diversion_asymmetry`）**：
     第 16 条要求事先通知五项事项，第 86 条第 2 项仅列三项而遗漏“驶离时间”与“装卸货物、
     物品时间”；第 14 条第 3 款仅明禁改驶境外，第 86 条第 7 项另罚擅自改驶境内未设关地。
   - **第 89、90 条企业与个人从业禁止不对称定理（`art89_art90_entity_vs_individual_ban_asymmetry`）**：
     非法代理情节严重或向海关行贿时，报关企业/收发货人面临“禁止其从事报关活动”，而报关人员
     个人条文未规定从业禁止（反映 2021 年第六次修正取消报关人员资格许可后的条文遗留差异）。
3. **扣留物禁处与税收抵缴变卖双读分歧、执行、赔偿与附则（第 92–102 条）**：
   - **第 92 条第 1 款 vs 第 60(1)(3)/61(2) 条双读分歧定理（`art92_vs_tax_sale_divergence`）**：
     回应第 92 条与第 6、61 条规范张力线索，使用 `CnLaw.Kernel.Interpretation.DisagreeOn`
     并列建模“覆盖全部依法扣留的宽泛文义读法”与“限于违法调查扣留的体系限定读法”。
   - 第 93 条行政复议/起诉阻断逾期抵缴执行；第 94–95 条查验损坏实际损失赔偿与违法扣留赔偿；
     第 96–99 条工作人员、财政审计、泄密与未回避追责；第 100–102 条六项法定术语界定、
     经济特区国务院另行规定与 1987-07-01 原施行日及 1951 年暂行海关法废止记录。

## 共同计算口径与边界
- 所有事实要件均以 `CnLaw.Organization.FactStatus` 三值逻辑保留未决；涉及公历日期使用
  `CnLaw.Kernel.TimePeriod.Ymd`。
- 本模块揭示的不对称与双解释分歧均如实标注其规范类型，不越权替代法学专家定性。
-/

namespace CnLaw.Semantics.Administrative.CustomsLaw.SupervisionAndLiability

open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.Interpretation

@[legal_auxiliary "三值逻辑中否定成立的等价条件，不承载具体法条判断"]
private theorem not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值逻辑中析取成立的等价条件，不承载具体法条判断"]
private theorem or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-! ## 第七十一条至第八十一条：执法监督、工作人员禁令、五岗分离与回避 -/

/-- 第 71 条海关履职四项基本准则输入。 -/
@[legal_model] structure EnforcementPrincipleInput where
  observesLaw : FactStatus
  safeguardsNationalInterests : FactStatus
  actsWithinStatutoryAuthorityAndProcedure : FactStatus
  acceptsSupervision : FactStatus

@[legal_model] def enforcementPrincipleRule : LegalModel (EnforcementPrincipleInput → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_010", "2021-04-29"⟩ 71 "1"
       "海关履行职责，必须遵守法律，维护国家利益，依照法定职权和法定程序严格执法，接受监督。"
     methods := [.literal]
     conclusion := "海关履职合法性要求同时满足守法、维护国家利益、依职权与程序严格执法以及接受监督四项基本准则。"
     scopeNote := "系第七章总括性履职标准，具体外部与内部监督机制见第72至81条。"
     externalFacts := ["执法行为是否遵守法律、维护国家利益、符合法定职权与程序及接受监督。"] },
   fun i =>
     i.observesLaw.and
       (i.safeguardsNationalInterests.and
         (i.actsWithinStatutoryAuthorityAndProcedure.and i.acceptsSupervision))⟩

theorem art71_enforcementPrinciple_iff (i : EnforcementPrincipleInput) :
    enforcementPrincipleRule.expected i = .established ↔
      i.observesLaw = .established ∧
      i.safeguardsNationalInterests = .established ∧
      i.actsWithinStatutoryAuthorityAndProcedure = .established ∧
      i.acceptsSupervision = .established := by
  simp [enforcementPrincipleRule, FactStatus.and_eq_established_iff]

/-- 第 72 条海关工作人员十项禁止行为枚举。 -/
@[legal_model, legal_action] inductive StaffProhibitedAct where
  | shieldOrColludeSmuggling
  | unlawfulDetentionOrSearch
  | abusePositionForPrivateGain
  | solicitOrAcceptBribe
  | leakSecrets
  | abusePowerOrDelaySupervision
  | buyDivideOrOccupyConfiscatedGoods
  | engageInProfitBusiness
  | violateProcedureOrExceedAuthority
  | otherUnlawfulAct
  deriving DecidableEq, Repr

@[legal_model] def staffProhibitedActs : LegalModel (List StaffProhibitedAct) :=
  ⟨{ source := enforcementPrincipleRule.reading.source.atPosition 72 "1"
       "海关工作人员必须秉公执法，廉洁自律，忠于职守，文明服务，不得有下列行为："
     supporting :=
       [⟨enforcementPrincipleRule.reading.source.atPosition 72 "1.1"
          "（一）包庇、纵容走私或者与他人串通进行走私；", .relatedProvision, "第72条第1款第1项。"⟩,
        ⟨enforcementPrincipleRule.reading.source.atPosition 72 "1.2"
          "（二）非法限制他人人身自由，非法检查他人身体、住所或者场所，非法检查、扣留进出境运输工具、货物、物品；", .relatedProvision, "第72条第1款第2项。"⟩,
        ⟨enforcementPrincipleRule.reading.source.atPosition 72 "1.3"
          "（三）利用职权为自己或者他人谋取私利；", .relatedProvision, "第72条第1款第3项。"⟩,
        ⟨enforcementPrincipleRule.reading.source.atPosition 72 "1.4"
          "（四）索取、收受贿赂；", .relatedProvision, "第72条第1款第4项。"⟩,
        ⟨enforcementPrincipleRule.reading.source.atPosition 72 "1.5"
          "（五）泄露国家秘密、商业秘密和海关工作秘密；", .relatedProvision, "第72条第1款第5项。"⟩,
        ⟨enforcementPrincipleRule.reading.source.atPosition 72 "1.6"
          "（六）滥用职权，故意刁难，拖延监管、查验；", .relatedProvision, "第72条第1款第6项。"⟩,
        ⟨enforcementPrincipleRule.reading.source.atPosition 72 "1.7"
          "（七）购买、私分、占用没收的走私货物、物品；", .relatedProvision, "第72条第1款第7项。"⟩,
        ⟨enforcementPrincipleRule.reading.source.atPosition 72 "1.8"
          "（八）参与或者变相参与营利性经营活动；", .relatedProvision, "第72条第1款第8项。"⟩,
        ⟨enforcementPrincipleRule.reading.source.atPosition 72 "1.9"
          "（九）违反法定程序或者超越权限执行职务；", .relatedProvision, "第72条第1款第9项。"⟩,
        ⟨enforcementPrincipleRule.reading.source.atPosition 72 "1.10"
          "（十）其他违法行为。", .relatedProvision, "第72条第1款第10项。"⟩]
     methods := [.literal]
     conclusion := "第72条列明九类具体禁止行为并设第10项其他违法行为兜底，任一行为均构成工作人员违法禁令触发。"
     scopeNote := "对应行政处分、没收违法所得与刑事追责见第96条。" },
   [.shieldOrColludeSmuggling, .unlawfulDetentionOrSearch, .abusePositionForPrivateGain,
    .solicitOrAcceptBribe, .leakSecrets, .abusePowerOrDelaySupervision,
    .buyDivideOrOccupyConfiscatedGoods, .engageInProfitBusiness,
    .violateProcedureOrExceedAuthority, .otherUnlawfulAct]⟩

@[legal_model] def staffProhibitedActTerms :
    LegalModel.EnumerationMapping staffProhibitedActs where
  entries :=
    [("包庇、纵容走私", [.shieldOrColludeSmuggling]),
     ("非法限制他人人身自由", [.unlawfulDetentionOrSearch]),
     ("利用职权为自己或者他人谋取私利", [.abusePositionForPrivateGain]),
     ("索取、收受贿赂", [.solicitOrAcceptBribe]),
     ("泄露国家秘密", [.leakSecrets]),
     ("滥用职权", [.abusePowerOrDelaySupervision]),
     ("购买、私分、占用", [.buyDivideOrOccupyConfiscatedGoods]),
     ("营利性经营活动", [.engageInProfitBusiness]),
     ("违反法定程序", [.violateProcedureOrExceedAuthority]),
     ("其他违法行为", [.otherUnlawfulAct])]

@[legal_model] def staffProhibitedActActions :
    LegalModel (StaffProhibitedAct → List Shared.ActionVocabulary.Action) :=
  ⟨staffProhibitedActs.reading, fun
    | .shieldOrColludeSmuggling | .abusePositionForPrivateGain | .engageInProfitBusiness
    | .violateProcedureOrExceedAuthority | .otherUnlawfulAct => [.conduct]
    | .unlawfulDetentionOrSearch | .abusePowerOrDelaySupervision => [.examine, .takeMeasure]
    | .solicitOrAcceptBribe => [.receive]
    | .leakSecrets => [.preserveSecret]
    | .buyDivideOrOccupyConfiscatedGoods => [.encroach, .misappropriate]⟩

/-- 第 72 条：判断工作人员行为是否触发十项禁令；第 10 项须另行核定构成其他违法行为。 -/
@[legal_model] def staffProhibitionRule :
    LegalModel (StaffProhibitedAct → FactStatus → FactStatus → FactStatus) :=
  ⟨{ staffProhibitedActs.reading with
     conclusion := "海关工作人员实施前九项任一明列行为即触发禁令；第10项须独立核实构成其他违法行为。"
     scopeNote := "仅判定第72条禁止行为成立，具体处分梯度另见第96条及公务员法、公职人员政务处分法。"
     externalFacts := ["行为类别、主体是否为海关工作人员、第10项情形下是否核定构成其他违法行为。"] },
   fun act isCustomsStaff qualifiesOtherUnlawful =>
     isCustomsStaff.and (if act = .otherUnlawfulAct then qualifiesOtherUnlawful else .established)⟩

theorem art72_staffProhibition_iff (act : StaffProhibitedAct) (s q : FactStatus) :
    staffProhibitionRule.expected act s q = .established ↔
      s = .established ∧ (act = .otherUnlawfulAct → q = .established) := by
  by_cases h : act = .otherUnlawfulAct <;>
    simp [staffProhibitionRule, h, FactStatus.and_eq_established_iff]

/-- 第 73 条人员录用、专业任职与定期考核不合格禁上岗输入。 -/
@[legal_model] structure StaffQualificationInput where
  hasProfessionalKnowledgeAndRequirements : FactStatus
  recruitedViaOpenExamAndMerit : FactStatus
  underwentPeriodicTrainingAndExam : FactStatus
  passedPeriodicExam : FactStatus

/-- 第 73 条四款依次输出：（1）录用与专业任职合规、（2）继续上岗执行职务资格（经定期考核
不合格的，绝对禁止继续上岗执行职务）。 -/
@[legal_model] def staffQualificationRule :
    LegalModel (StaffQualificationInput → FactStatus × FactStatus) :=
  ⟨{ source := enforcementPrincipleRule.reading.source.atPosition 73 "4"
       "海关应当有计划地对其工作人员进行政治思想、法制、海关业务培训和考核。海关工作人员必须定期接受培训和考核，经考核不合格的，不得继续上岗执行职务。"
     supporting :=
       [⟨enforcementPrincipleRule.reading.source.atPosition 73 "1"
          "海关应当根据依法履行职责的需要，加强队伍建设，使海关工作人员具有良好的政治、业务素质。", .relatedProvision, "第73条第1款。"⟩,
        ⟨enforcementPrincipleRule.reading.source.atPosition 73 "2"
          "海关专业人员应当具有法律和相关专业知识，符合海关规定的专业岗位任职要求。", .relatedProvision, "第73条第2款。"⟩,
        ⟨enforcementPrincipleRule.reading.source.atPosition 73 "3"
          "海关招收工作人员应当按照国家规定，公开考试，严格考核，择优录用。", .relatedProvision, "第73条第3款。"⟩]
     methods := [.literal]
     conclusion := "海关工作人员须公开招考择优录用并符合专业岗位要求；必须定期接受培训考核，凡经考核不合格者不得继续上岗执行职务。"
     scopeNote := "仅判定第73条准入与继续上岗资格，不涉及具体岗位轮换。"
     externalFacts := ["是否具备专业任职条件、是否经公开考试严格考核择优录用、是否定期参训参考、考核是否合格。"] },
   fun i =>
     (i.hasProfessionalKnowledgeAndRequirements.and i.recruitedViaOpenExamAndMerit,
      i.underwentPeriodicTrainingAndExam.and i.passedPeriodicExam)⟩

theorem art73_failedExam_bars_duty (p r t : FactStatus) :
    (staffQualificationRule.expected ⟨p, r, t, .negated⟩).2 = .negated := by
  cases t <;> rfl

/-- 第 74 条海关关长定期交流、向上级述职与分级考核输入。 -/
@[legal_model] structure DirectorRotationInput where
  gaccImplementsPeriodicRotation : FactStatus
  directorReportsPeriodicallyToSuperior : FactStatus
  isDirectCustomsDirector : Bool
  assessedByGacc : FactStatus
  assessedByDirectCustoms : FactStatus

/-- 第 74 条：验证关长交流、述职及分级考核主体匹配（直属海关关长由海关总署考核，隶属海关关长
由直属海关考核）。 -/
@[legal_model] def directorRotationAndReviewRule : LegalModel (DirectorRotationInput → FactStatus) :=
  ⟨{ source := enforcementPrincipleRule.reading.source.atPosition 74 "2"
       "海关关长定期向上一级海关述职，如实陈述其执行职务情况。海关总署应当定期对直属海关关长进行考核，直属海关应当定期对隶属海关关长进行考核。"
     supporting :=
       [⟨enforcementPrincipleRule.reading.source.atPosition 74 "1"
          "海关总署应当实行海关关长定期交流制度。", .relatedProvision, "第74条第1款关长定期交流制度。"⟩]
     methods := [.literal]
     conclusion := "海关总署实行关长定期交流并考核直属海关关长；直属海关考核隶属海关关长；各级关长均须定期向上一级海关如实述职。"
     scopeNote := "体现垂直管理下的分级考核对应关系。"
     externalFacts := ["是否实行定期交流、是否定期如实述职、关长层级及对应考核机关履行情况。"] },
   fun i =>
     let assessorOk := if i.isDirectCustomsDirector then i.assessedByGacc else i.assessedByDirectCustoms
     i.gaccImplementsPeriodicRotation.and (i.directorReportsPeriodicallyToSuperior.and assessorOk)⟩

theorem art74_directorAssessment_hierarchy (rot rep ag ad : FactStatus) :
    directorRotationAndReviewRule.expected ⟨rot, rep, true, ag, ad⟩ =
      rot.and (rep.and ag) ∧
    directorRotationAndReviewRule.expected ⟨rot, rep, false, ag, ad⟩ =
      rot.and (rep.and ad) := by
  exact ⟨rfl, rfl⟩

/-- 第 75 条双轨外部监督：输出 `(supervisoryCommissionOversight, procuratorateOversight)`。
海关行政执法受监察机关监督，缉私警察侦查活动受人民检察院监督。 -/
@[legal_model] def externalOversightRule :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := enforcementPrincipleRule.reading.source.atPosition 75 "1"
       "海关及其工作人员的行政执法活动，依法接受监察机关的监督；缉私警察进行侦查活动，依法接受人民检察院的监督。"
     methods := [.literal]
     conclusion := "行政执法活动归监察机关依法监督，缉私警察刑事侦查活动归人民检察院依法监督。"
     scopeNote := "仅确立第75条两类外部监督轨道对应关系，不排斥行政诉讼等司法审查。"
     externalFacts := ["行为是否属海关行政执法活动、是否属缉私警察侦查活动。"] },
   fun isAdminEnforcement isAntiSmugglingInvestigation =>
     (isAdminEnforcement, isAntiSmugglingInvestigation)⟩

theorem art75_externalOversight_separation :
    externalOversightRule.expected .established .negated = (.established, .negated) ∧
    externalOversightRule.expected .negated .established = (.negated, .established) := by
  exact ⟨rfl, rfl⟩

/-- 第 76 条：审计机关对海关财政收支实施审计监督，并对与国家财政收支有关事项享有专项审计调查权。 -/
@[legal_model] def fiscalAuditSupervisionRule :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := enforcementPrincipleRule.reading.source.atPosition 76 "1"
       "审计机关依法对海关的财政收支进行审计监督，对海关办理的与国家财政收支有关的事项，有权进行专项审计调查。"
     methods := [.literal]
     conclusion := "审计机关对海关财政收支负常规审计监督权，对与国家财政收支有关的海关办理事项享有专项审计调查权。"
     scopeNote := "违法财政收支的后续处理与处分见第97条。"
     externalFacts := ["事项是否属海关财政收支、是否与国家财政收支有关。"] },
   fun isCustomsFiscalActivity relatesToStateFiscalActivity =>
     (isCustomsFiscalActivity, relatesToStateFiscalActivity)⟩

theorem art76_auditSupervision_iff (f r : FactStatus) :
    fiscalAuditSupervisionRule.expected f r = (.established, .established) ↔
      f = .established ∧ r = .established := by
  simp [fiscalAuditSupervisionRule]

/-- 第 77 条：上级海关对下级海关执法活动负依法监督义务，认为下级处理或决定不适当的，
可以依法予以变更或者撤销。输出 `(supervisionDuty, mayModifyOrRevoke)`。 -/
@[legal_model] def superiorCustomsOversightRule :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := enforcementPrincipleRule.reading.source.atPosition 77 "1"
       "上级海关应当对下级海关的执法活动依法进行监督。上级海关认为下级海关作出的处理或者决定不适当的，可以依法予以变更或者撤销。"
     methods := [.literal]
     conclusion := "上级海关对下级执法负监督义务；认定下级处理或决定不适当是依法变更或撤销的实质条件。"
     scopeNote := "“不适当”既含违法也含明显不当，须由上级海关依法审查认定。"
     externalFacts := ["是否存在上下级海关隶属关系、上级海关是否认为下级处理或决定不适当。"] },
   fun isSuperiorSubordinate deemedInappropriate =>
     (isSuperiorSubordinate, isSuperiorSubordinate.and deemedInappropriate)⟩

theorem art77_modifyOrRevoke_iff (s d : FactStatus) :
    (superiorCustomsOversightRule.expected s d).2 = .established ↔
      s = .established ∧ d = .established := by
  simp [superiorCustomsOversightRule, FactStatus.and_eq_established_iff]

/-- 第 78 条：海关须建立健全内部监督制度，检查工作人员守法守纪情况。 -/
@[legal_model] def internalSupervisionRule : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := enforcementPrincipleRule.reading.source.atPosition 78 "1"
       "海关应当依照本法和其他有关法律、行政法规的规定，建立健全内部监督制度，对其工作人员执行法律、行政法规和遵守纪律的情况，进行监督检查。"
     methods := [.literal]
     conclusion := "海关内部监督合规要求同时建立健全内部监督制度并对工作人员执行法律法规及守纪情况开展监督检查。"
     scopeNote := "仅判定制度建立与检查履行两项法定要素。"
     externalFacts := ["是否建立健全内部监督制度、是否对工作人员守法守纪情况开展监督检查。"] },
   fun systemEstablished conductsInspection => systemEstablished.and conductsInspection⟩

theorem art78_internalSupervision_iff (e c : FactStatus) :
    internalSupervisionRule.expected e c = .established ↔ e = .established ∧ c = .established := by
  simp [internalSupervisionRule, FactStatus.and_eq_established_iff]

/-- 第 79 条海关内部须相互分离、相互制约的五大主要岗位枚举。 -/
@[legal_model, legal_non_action] inductive CoreCustomsPost where
  | documentReview
  | physicalInspection
  | goodsRelease
  | postClearanceAudit
  | caseInvestigation
  deriving DecidableEq, Repr

@[legal_model] def coreCustomsPosts : LegalModel (List CoreCustomsPost) :=
  ⟨{ source := enforcementPrincipleRule.reading.source.atPosition 79 "1"
       "海关内部负责审单、查验、放行、稽查和调查等主要岗位的职责权限应当明确，并相互分离、相互制约。"
     methods := [.literal]
     conclusion := "第79条明确列出审单、查验、放行、稽查、调查五个核心岗位，要求职责权限明确并相互分离制约。"
     scopeNote := "“等”字保留其他需分离制约岗位的扩展空间。" },
   [.documentReview, .physicalInspection, .goodsRelease, .postClearanceAudit, .caseInvestigation]⟩

@[legal_model] def coreCustomsPostTerms : LegalModel.EnumerationMapping coreCustomsPosts where
  entries :=
    [("审单", [.documentReview]),
     ("查验", [.physicalInspection]),
     ("放行", [.goodsRelease]),
     ("稽查", [.postClearanceAudit]),
     ("调查", [.caseInvestigation])]

/-- 第 79 条：检查同一具体事项中两个不同核心岗位是否满足职责明确且由不同岗位人员相互分离承担。 -/
@[legal_model] def separationOfPostsRule :
    LegalModel (CoreCustomsPost → CoreCustomsPost → FactStatus → FactStatus → FactStatus) :=
  ⟨{ coreCustomsPosts.reading with
     conclusion := "同一业务流转中涉及两个不同主要岗位时，须同时满足职责权限明确与岗位人员相互分离；若同一人员混任两个不同主要岗位则违反第79条分离制约要求。"
     scopeNote := "同一岗位内部协同不构成跨岗位混任。"
     externalFacts := ["两个岗位类别、职责权限是否明确、是否由不同人员分离履职。"] },
   fun p1 p2 dutiesClear distinctAssignees =>
     dutiesClear.and (if p1 = p2 then .established else distinctAssignees)⟩

theorem art79_incompatible_posts_require_separation :
    separationOfPostsRule.expected .physicalInspection .goodsRelease .established .negated = .negated ∧
    separationOfPostsRule.expected .physicalInspection .goodsRelease .established .established = .established := by
  exact ⟨rfl, rfl⟩

/-- 第 80 条控告检举权、及时查处与双机关保密义务：
输出 `(complaintRight, timelyInvestigationDuty, dualOrganConfidentialityDuty)`。 -/
@[legal_model] def complaintAndConfidentialityRule :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := enforcementPrincipleRule.reading.source.atPosition 80 "1"
       "任何单位和个人均有权对海关及其工作人员的违法、违纪行为进行控告、检举。收到控告、检举的机关有权处理的，应当依法按照职责分工及时查处。收到控告、检举的机关和负责查处的机关应当为控告人、检举人保密。"
     methods := [.literal]
     conclusion := "任何单位和个人对海关违法违纪行为均有权控告检举；有权处理的接收机关须依法及时查处；接收机关与负责查处机关均对控告检举人负保密义务。"
     scopeNote := "违反保密义务的行政处分见第98条。"
     externalFacts := ["控告检举是否指向海关及其工作人员违法违纪、接收机关是否有权处理、是否存在有效控告检举人。"] },
   fun targetsCustomsMisconduct receivingOrganCompetent hasComplainant =>
     (targetsCustomsMisconduct,
      targetsCustomsMisconduct.and receivingOrganCompetent,
      hasComplainant)⟩

theorem art80_complaint_iff (t c h : FactStatus) :
    (complaintAndConfidentialityRule.expected t c h).2.1 = .established ↔
      t = .established ∧ c = .established := by
  simp [complaintAndConfidentialityRule, FactStatus.and_eq_established_iff]

/-- 第 81 条海关工作人员调查处理违法案件三项法定回避情形枚举。 -/
@[legal_model, legal_non_action] inductive RecusalGround where
  | partyOrCloseRelative
  | selfOrCloseRelativeHasInterest
  | otherRelationshipAffectingFairness
  deriving DecidableEq, Repr

@[legal_model] def recusalGrounds : LegalModel (List RecusalGround) :=
  ⟨{ source := enforcementPrincipleRule.reading.source.atPosition 81 "1"
       "海关工作人员在调查处理违法案件时，遇有下列情形之一的，应当回避："
     supporting :=
       [⟨enforcementPrincipleRule.reading.source.atPosition 81 "1.1"
          "（一）是本案的当事人或者是当事人的近亲属；", .relatedProvision, "第81条第1款第1项。"⟩,
        ⟨enforcementPrincipleRule.reading.source.atPosition 81 "1.2"
          "（二）本人或者其近亲属与本案有利害关系；", .relatedProvision, "第81条第1款第2项。"⟩,
        ⟨enforcementPrincipleRule.reading.source.atPosition 81 "1.3"
          "（三）与本案当事人有其他关系，可能影响案件公正处理的。", .relatedProvision, "第81条第1款第3项。"⟩]
     methods := [.literal]
     conclusion := "调查处理违法案件时，只要三项法定回避情形中任一项成立，海关工作人员即负强制回避义务。"
     scopeNote := "未依法回避的行政处分责任见第99条。" },
   [.partyOrCloseRelative, .selfOrCloseRelativeHasInterest, .otherRelationshipAffectingFairness]⟩

@[legal_model] def recusalGroundTerms : LegalModel.EnumerationMapping recusalGrounds where
  entries :=
    [("是本案的当事人或者是当事人的近亲属", [.partyOrCloseRelative]),
     ("本人或者其近亲属与本案有利害关系", [.selfOrCloseRelativeHasInterest]),
     ("与本案当事人有其他关系，可能影响案件公正处理的", [.otherRelationshipAffectingFairness])]

/-- 第 81 条：调查处理违法案件且任一回避事由成立时，必须回避。 -/
@[legal_model] def mandatoryRecusalRule :
    LegalModel (FactStatus → (RecusalGround → FactStatus) → FactStatus) :=
  ⟨{ recusalGrounds.reading with
     conclusion := "三项回避事由构成析取触发条件，任一成立即触发强制回避义务。"
     scopeNote := "是否构成“可能影响案件公正处理”由外部核实。"
     externalFacts := ["是否在调查处理违法案件、三项回避事由各自的核实状态。"] },
   fun handlingUnlawfulCase g =>
     handlingUnlawfulCase.and
       ((g .partyOrCloseRelative).or
         ((g .selfOrCloseRelativeHasInterest).or (g .otherRelationshipAffectingFairness)))⟩

theorem art81_recusal_iff (h : FactStatus) (g : RecusalGround → FactStatus) :
    mandatoryRecusalRule.expected h g = .established ↔
      h = .established ∧
      (g .partyOrCloseRelative = .established ∨
       g .selfOrCloseRelativeHasInterest = .established ∨
       g .otherRelationshipAffectingFairness = .established) := by
  simp [mandatoryRecusalRule, FactStatus.and_eq_established_iff, or_eq_established_iff]

/-! ## 第八十二条至第九十一条：走私、准走私、通谋帮助与行政违规罚则及不对称定理 -/

/-- 第 82 条走私行为三类法定模式枚举。 -/
@[legal_model, legal_non_action] inductive SmugglingMode where
  | crossBorderProhibitedRestrictedOrDutiable
  | unauthorizedDomesticSaleOfSupervised
  | otherEvasionConstitutingSmuggling
  deriving DecidableEq, Repr

@[legal_model] def smugglingModes : LegalModel (List SmugglingMode) :=
  ⟨{ source := enforcementPrincipleRule.reading.source.atPosition 82 "1"
       "违反本法及有关法律、行政法规，逃避海关监管，偷逃应纳税款、逃避国家有关进出境的禁止性或者限制性管理，有下列情形之一的，是走私行为："
     supporting :=
       [⟨enforcementPrincipleRule.reading.source.atPosition 82 "1.1"
          "（一）运输、携带、邮寄国家禁止或者限制进出境货物、物品或者依法应当缴纳税款的货物、物品进出境的；", .relatedProvision, "第82条第1款第1项。"⟩,
        ⟨enforcementPrincipleRule.reading.source.atPosition 82 "1.2"
          "（二）未经海关许可并且未缴纳应纳税款、交验有关许可证件，擅自将保税货物、特定减免税货物以及其他海关监管货物、物品、进境的境外运输工具，在境内销售的；", .relatedProvision, "第82条第1款第2项。"⟩,
        ⟨enforcementPrincipleRule.reading.source.atPosition 82 "1.3"
          "（三）有逃避海关监管，构成走私的其他行为的。", .relatedProvision, "第82条第1款第3项。"⟩]
     methods := [.literal]
     conclusion := "第82条第1款界定走私须具备违法、逃避海关监管及偷逃税款或逃避禁限管理目的，并符合三类法定行为模式之一。"
     scopeNote := "第1项同时涵盖应税货物与应税物品，与第83条第2项后段形成鲜明对比。" },
   [.crossBorderProhibitedRestrictedOrDutiable, .unauthorizedDomesticSaleOfSupervised,
    .otherEvasionConstitutingSmuggling]⟩

@[legal_model] def smugglingModeTerms : LegalModel.EnumerationMapping smugglingModes where
  entries :=
    [("运输、携带、邮寄", [.crossBorderProhibitedRestrictedOrDutiable]),
     ("在境内销售", [.unauthorizedDomesticSaleOfSupervised]),
     ("构成走私的其他行为", [.otherEvasionConstitutingSmuggling])]

/-- 第 82 条走私处罚结果（显式区分“必处罚款”与“可以并处罚款”以揭示与第 84 条的罚则倒挂）。 -/
@[legal_model] structure SmugglingLiabilityOutcome where
  isSmuggling : FactStatus
  criminalLiability : FactStatus
  mandatoryConfiscation : FactStatus
  mandatoryFine : FactStatus
  discretionaryFineAllowed : FactStatus
  deriving DecidableEq, Repr

/-- 第 82 条走私输入。 -/
@[legal_model] structure SmugglingInput where
  mode : SmugglingMode
  violatesLawAndEvadesSupervision : FactStatus
  evadesTaxOrProhibitionControl : FactStatus
  modeActCommitted : FactStatus
  constitutesCrime : FactStatus

/-- 第 82 条三款规则：构成走私且构成犯罪的依法追究刑事责任；尚不构成犯罪的，强制没收走私
货物物品及违法所得，但罚款为裁量性“**可以**并处罚款”（`mandatoryFine = .negated`）。 -/
@[legal_model] def smugglingLiabilityRule :
    LegalModel (SmugglingInput → SmugglingLiabilityOutcome) :=
  ⟨{ smugglingModes.reading with
     supporting := smugglingModes.reading.supporting ++
       [⟨enforcementPrincipleRule.reading.source.atPosition 82 "2"
          "有前款所列行为之一，尚不构成犯罪的，由海关没收走私货物、物品及违法所得，可以并处罚款；专门或者多次用于掩护走私的货物、物品，专门或者多次用于走私的运输工具，予以没收，藏匿走私货物、物品的特制设备，责令拆毁或者没收。",
          .relatedProvision, "第82条第2款规定尚不构成犯罪时的强制没收与裁量“可以并处罚款”。"⟩,
        ⟨enforcementPrincipleRule.reading.source.atPosition 82 "3"
          "有第一款所列行为之一，构成犯罪的，依法追究刑事责任。",
          .relatedProvision, "第82条第3款规定构成犯罪时的刑事责任。"⟩]
     methods := [.literal, .systematic]
     conclusion := "走私正犯尚不构成犯罪时，强制没收走私货品及违法所得，但并处罚款属裁量性“可以并处罚款”，允许不并处罚款。"
     scopeNote := "本法自身未规定罚款数额上限，具体幅度授权《海关行政处罚实施条例》第9条规定。"
     externalFacts := ["行为模式、是否违法逃避监管、是否偷逃税款或逃避禁限管理、是否实施该模式行为、是否构成犯罪。"] },
   fun i =>
     let smg := i.violatesLawAndEvadesSupervision.and (i.evadesTaxOrProhibitionControl.and i.modeActCommitted)
     let nonCrim := smg.and i.constitutesCrime.not
     { isSmuggling := smg
       criminalLiability := smg.and i.constitutesCrime
       mandatoryConfiscation := nonCrim
       mandatoryFine := .negated
       discretionaryFineAllowed := nonCrim }⟩

theorem art82_smugglingLiability_iff (i : SmugglingInput) :
    (smugglingLiabilityRule.expected i).isSmuggling = .established ↔
      i.violatesLawAndEvadesSupervision = .established ∧
      i.evadesTaxOrProhibitionControl = .established ∧
      i.modeActCommitted = .established := by
  simp [smugglingLiabilityRule, FactStatus.and_eq_established_iff]

/-- 第 83 条第 2 项海上准走私对象分类（显式区分“货物”与“物品”）。 -/
@[legal_model, legal_non_action] inductive MaritimeObjectKind where
  | goods
  | articles
  deriving DecidableEq, Repr

@[legal_model] def maritimeObjectKinds : LegalModel (List MaritimeObjectKind) :=
  ⟨{ source := enforcementPrincipleRule.reading.source.atPosition 83 "1.2"
       "（二）在内海、领海、界河、界湖，船舶及所载人员运输、收购、贩卖国家禁止或者限制进出境的货物、物品，或者运输、收购、贩卖依法应当缴纳税款的货物，没有合法证明的。"
     methods := [.literal]
     conclusion := "第83条第2项前段禁限对象并列“货物、物品”，后段应税对象原文仅写“货物”而未写“物品”。"
     scopeNote := "严格忠实于2021版原文用语，不擅自向后段补入“物品”。" },
   [.goods, .articles]⟩

@[legal_model] def maritimeObjectKindTerms : LegalModel.EnumerationMapping maritimeObjectKinds where
  entries :=
    [("货物", [.goods]),
     ("物品", [.articles])]

/-- 第 83 条准走私输入。 -/
@[legal_model] structure QuasiSmugglingInput where
  directPurchaseFromSmuggler : FactStatus
  inBoundaryWatersWithoutProof : FactStatus
  objectKind : MaritimeObjectKind
  isProhibitedOrRestricted : FactStatus
  isDutiable : FactStatus

/-- 第 83 条：满足第 1 项直接向走私人非法收购，或满足第 2 项海上无合法证明运输收购贩卖
（禁限货物/物品，或仅限应税货物）的，按走私行为论处并依第 82 条处罚。 -/
@[legal_model] def quasiSmugglingRule : LegalModel (QuasiSmugglingInput → FactStatus) :=
  ⟨{ source := enforcementPrincipleRule.reading.source.atPosition 83 "1"
       "有下列行为之一的，按走私行为论处，依照本法第八十二条的规定处罚："
     supporting :=
       [⟨enforcementPrincipleRule.reading.source.atPosition 83 "1.1"
          "（一）直接向走私人非法收购走私进口的货物、物品的；", .relatedProvision, "第83条第1款第1项直接向走私人非法收购。"⟩,
        ⟨maritimeObjectKinds.reading.source, .relatedProvision, "第83条第1款第2项海上无合法证明运输收购贩卖。"⟩]
     methods := [.literal]
     conclusion := "第83条两项准走私均转依第82条处罚；其中第2项后段依法应当缴纳税款情形的字面适用范围仅含货物不含物品。"
     scopeNote := "反隐藏冲突铁律：如实呈现应税物品在海上准走私条款中的文义落空，交由法学复核定性。"
     externalFacts := ["是否直接向走私人非法收购、是否在规定水域无合法证明运销、对象为货物抑或物品、是否属禁限或应税对象。"] },
   fun i =>
     let item2Target :=
       i.isProhibitedOrRestricted.or
         (match i.objectKind with
          | .goods => i.isDutiable
          | .articles => .negated)
     i.directPurchaseFromSmuggler.or (i.inBoundaryWatersWithoutProof.and item2Target)⟩

/-- 第 83 条第 2 项海上无证明运销应税“货物 vs 物品”范围不对称定理：
在内海、领海、界河、界湖无合法证明运输非禁限的依法应税**货物**构成第 83 条准走私，
但同等条件下运输非禁限的依法应税**物品**按第 83 条第 2 项字面不落入准走私范围
（对照第 82 条第 1 款第 1 项明确涵盖应税“货物、物品”）。 -/
theorem art83p2_dutiable_articles_omission :
    quasiSmugglingRule.expected ⟨.negated, .established, .goods, .negated, .established⟩ = .established ∧
    quasiSmugglingRule.expected ⟨.negated, .established, .articles, .negated, .established⟩ = .negated ∧
    quasiSmugglingRule.expected ⟨.negated, .established, .articles, .established, .negated⟩ = .established := by
  exact ⟨rfl, rfl, rfl⟩

/-- 第 83 条第（一）（二）项准走私两路析取对任意对象与事实的三态充要刻画：
1. 肯定：直接向走私人非法收购成立，或在规定水域无合法证明运销且对象属禁限货物/物品或应税货物；
2. 否定：直接向走私人非法收购否定，且（规定水域无证运销否定，或对象既非禁限亦非应税货物）；
3. 未定：其余待查边界（不并入肯定或否定）。 -/
theorem art83_quasiSmuggling_tri_state_iff (i : QuasiSmugglingInput) :
    (quasiSmugglingRule.expected i = .established ↔
      i.directPurchaseFromSmuggler = .established ∨
      (i.inBoundaryWatersWithoutProof = .established ∧
        (i.isProhibitedOrRestricted = .established ∨
          (i.objectKind = .goods ∧ i.isDutiable = .established)))) ∧
    (quasiSmugglingRule.expected i = .negated ↔
      i.directPurchaseFromSmuggler = .negated ∧
      (i.inBoundaryWatersWithoutProof = .negated ∨
        (i.isProhibitedOrRestricted = .negated ∧
          (i.objectKind = .articles ∨ i.isDutiable = .negated)))) ∧
    (quasiSmugglingRule.expected i = .undetermined ↔
      (i.directPurchaseFromSmuggler ≠ .established ∧
        ¬ (i.inBoundaryWatersWithoutProof = .established ∧
          (i.isProhibitedOrRestricted = .established ∨
            (i.objectKind = .goods ∧ i.isDutiable = .established)))) ∧
      (i.directPurchaseFromSmuggler = .undetermined ∨
        (i.inBoundaryWatersWithoutProof ≠ .negated ∧
          (i.isProhibitedOrRestricted ≠ .negated ∨
            (i.objectKind = .goods ∧ i.isDutiable ≠ .negated))))) := by
  cases i with
  | mk dp wb ok pr du =>
    cases dp <;> cases wb <;> cases ok <;> cases pr <;> cases du <;> decide

/-- 第 83 条第（一）项陆上直接非法收购独立成立、撤去后双支不触发及待查边界显式复验见证。 -/
theorem art83_direct_purchase_and_undetermined_witnesses :
    quasiSmugglingRule.expected ⟨.established, .negated, .goods, .negated, .negated⟩ = .established ∧
    quasiSmugglingRule.expected ⟨.negated, .negated, .goods, .negated, .negated⟩ = .negated ∧
    quasiSmugglingRule.expected ⟨.undetermined, .negated, .goods, .negated, .negated⟩ = .undetermined ∧
    quasiSmugglingRule.expected ⟨.negated, .undetermined, .goods, .negated, .established⟩ = .undetermined ∧
    quasiSmugglingRule.expected ⟨.negated, .established, .articles, .undetermined, .established⟩ = .undetermined := by
  decide

/-- 第 84 条伪造买卖海关单证与通谋提供便利输入。 -/
@[legal_model] structure SmugglingFacilitationInput where
  forgedAlteredOrTradedCustomsDocs : FactStatus
  conspiredProvidingFinancialOrDocAid : FactStatus
  conspiredProvidingTransportStorageMailOrOtherAid : FactStatus
  constitutesCrime : FactStatus

/-- 第 84 条结果：尚不构成犯罪的，由海关没收违法所得，“**并处**罚款”（必处罚款！）。 -/
@[legal_model] def smugglingFacilitationRule :
    LegalModel (SmugglingFacilitationInput → SmugglingLiabilityOutcome) :=
  ⟨{ source := enforcementPrincipleRule.reading.source.atPosition 84 "1"
       "伪造、变造、买卖海关单证，与走私人通谋为走私人提供贷款、资金、帐号、发票、证明、海关单证，与走私人通谋为走私人提供运输、保管、邮寄或者其他方便，构成犯罪的，依法追究刑事责任；尚不构成犯罪的，由海关没收违法所得，并处罚款。"
     methods := [.literal]
     conclusion := "第84条所列单证伪造买卖及与走私人通谋提供资金、运输、保管等便利行为，尚不构成犯罪时原文明确为强制“并处罚款”，而非第82条第2款对走私正犯的裁量“可以并处罚款”。"
     scopeNote := "跨规范核验：《海关行政处罚实施条例》第10条将通谋便利人按走私共同当事人转依第9条“可以并处”罚款，与上位法《海关法》第84条“并处罚款”存在刚性口径张力。"
     externalFacts := ["是否实施伪造变造买卖海关单证或与走私人通谋提供便利、是否构成犯罪。"] },
   fun i =>
     let act :=
       i.forgedAlteredOrTradedCustomsDocs.or
         (i.conspiredProvidingFinancialOrDocAid.or i.conspiredProvidingTransportStorageMailOrOtherAid)
     let nonCrim := act.and i.constitutesCrime.not
     { isSmuggling := act
       criminalLiability := act.and i.constitutesCrime
       mandatoryConfiscation := nonCrim
       mandatoryFine := nonCrim
       discretionaryFineAllowed := nonCrim }⟩

/-- 第 84 条 vs 第 82 条第 2 款非刑事走私“帮助犯必处罚款 vs 正犯裁量罚款”罚则倒挂定理：
在均尚不构成犯罪的行政处罚情形下：
- 第 82 条第 2 款对实施走私的正犯仅规定“可以并处罚款”（`mandatoryFine = .negated`）；
- 第 84 条对与走私人通谋提供运输、保管等便利的帮助犯却规定强制“并处罚款”（`mandatoryFine = .established`）。 -/
theorem art84_vs_art82_mandatory_fine_inversion :
    let principal := smugglingLiabilityRule.expected
      ⟨.crossBorderProhibitedRestrictedOrDutiable, .established, .established, .established, .negated⟩
    let facilitator := smugglingFacilitationRule.expected
      ⟨.negated, .negated, .established, .negated⟩
    principal.mandatoryConfiscation = .established ∧
    principal.mandatoryFine = .negated ∧
    principal.discretionaryFineAllowed = .established ∧
    facilitator.mandatoryFine = .established := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- 第 84 条伪造买卖单证与通谋提供便利全部五个输出分量对任意输入的全称充要刻画。 -/
theorem art84_smugglingFacilitation_iff (i : SmugglingFacilitationInput) :
    let act :=
      i.forgedAlteredOrTradedCustomsDocs = .established ∨
      i.conspiredProvidingFinancialOrDocAid = .established ∨
      i.conspiredProvidingTransportStorageMailOrOtherAid = .established
    ((smugglingFacilitationRule.expected i).isSmuggling = .established ↔ act) ∧
    ((smugglingFacilitationRule.expected i).criminalLiability = .established ↔
      act ∧ i.constitutesCrime = .established) ∧
    ((smugglingFacilitationRule.expected i).mandatoryConfiscation = .established ↔
      act ∧ i.constitutesCrime = .negated) ∧
    ((smugglingFacilitationRule.expected i).mandatoryFine = .established ↔
      act ∧ i.constitutesCrime = .negated) ∧
    ((smugglingFacilitationRule.expected i).discretionaryFineAllowed = .established ↔
      act ∧ i.constitutesCrime = .negated) := by
  cases i with
  | mk f a t c =>
    cases f <;> cases a <;> cases t <;> cases c <;> decide

/-- 第 85 条个人超量自用物品未申报责任：输出 `(orderBackTariff, discretionaryFine, confiscationTriggered)`。
注意：本条仅责令补缴关税并可以处以罚款，不触发没收（区别于第 82 条逃避监管走私）。 -/
@[legal_model] def undeclaredExcessSelfUseRule :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := enforcementPrincipleRule.reading.source.atPosition 85 "1"
       "个人携带、邮寄超过合理数量的自用物品进出境，未依法向海关申报的，责令补缴关税，可以处以罚款。"
     methods := [.literal]
     conclusion := "个人携带或邮寄超合理数量自用物品未依法申报的，强制责令补缴关税并可裁量处以罚款，但不适用走私没收。"
     scopeNote := "若存在藏匿伪装等逃避监管行为则可能落入第82条走私。"
     externalFacts := ["是否属个人携带或邮寄超合理数量的自用物品、是否未依法申报、是否无逃避监管走私行为。"] },
   fun isExcessSelfUse undeclared notSmuggling =>
     let trig := isExcessSelfUse.and (undeclared.and notSmuggling)
     (trig, trig, .negated)⟩

theorem art85_excessSelfUse_no_confiscation (e u n : FactStatus) :
    (undeclaredExcessSelfUseRule.expected e u n).2.2 = .negated ∧
    ((undeclaredExcessSelfUseRule.expected e u n).1 = .established ↔
      e = .established ∧ u = .established ∧ n = .established) := by
  simp [undeclaredExcessSelfUseRule, FactStatus.and_eq_established_iff]

/-- 第 86 条十三项违反海关监管规定行为枚举。 -/
@[legal_model, legal_non_action] inductive RegulatoryViolation where
  | nonCustomsPortMovement
  | omittedArrivalStayOrLocationChangeNotice
  | untrueDeclaration
  | refusalOfInspection
  | unauthorizedLoadingOrBoarding
  | unauthorizedDepartureFromPort
  | unauthorizedDiversionAbroadOrDomesticNonCustoms
  | unauthorizedDomesticTransportOperation
  | omittedForceMajeureReportWithoutJustification
  | unauthorizedDisposalOfSupervisedGoods
  | unauthorizedSealTampering
  | unexplainedLossOrFalseRecordsInCustody
  | otherRegulatoryViolation
  deriving DecidableEq, Repr

@[legal_model] def regulatoryViolations : LegalModel (List RegulatoryViolation) :=
  ⟨{ source := enforcementPrincipleRule.reading.source.atPosition 86 "1"
       "违反本法规定有下列行为之一的，可以处以罚款，有违法所得的，没收违法所得："
     supporting :=
       [⟨enforcementPrincipleRule.reading.source.atPosition 86 "1.1"
          "（一）运输工具不经设立海关的地点进出境的；", .relatedProvision, "第86条第1款第1项。"⟩,
        ⟨enforcementPrincipleRule.reading.source.atPosition 86 "1.2"
          "（二）不将进出境运输工具到达的时间、停留的地点或者更换的地点通知海关的；", .relatedProvision, "第86条第1款第2项。"⟩,
        ⟨enforcementPrincipleRule.reading.source.atPosition 86 "1.3"
          "（三）进出口货物、物品或者过境、转运、通运货物向海关申报不实的；", .relatedProvision, "第86条第1款第3项。"⟩,
        ⟨enforcementPrincipleRule.reading.source.atPosition 86 "1.4"
          "（四）不按照规定接受海关对进出境运输工具、货物、物品进行检查、查验的；", .relatedProvision, "第86条第1款第4项。"⟩,
        ⟨enforcementPrincipleRule.reading.source.atPosition 86 "1.5"
          "（五）进出境运输工具未经海关同意，擅自装卸进出境货物、物品或者上下进出境旅客的；", .relatedProvision, "第86条第1款第5项。"⟩,
        ⟨enforcementPrincipleRule.reading.source.atPosition 86 "1.6"
          "（六）在设立海关的地点停留的进出境运输工具未经海关同意，擅自驶离的；", .relatedProvision, "第86条第1款第6项。"⟩,
        ⟨enforcementPrincipleRule.reading.source.atPosition 86 "1.7"
          "（七）进出境运输工具从一个设立海关的地点驶往另一个设立海关的地点，尚未办结海关手续又未经海关批准，中途擅自改驶境外或者境内未设立海关的地点的；", .relatedProvision, "第86条第1款第7项。"⟩,
        ⟨enforcementPrincipleRule.reading.source.atPosition 86 "1.8"
          "（八）进出境运输工具，不符合海关监管要求或者未向海关办理手续，擅自兼营或者改营境内运输的；", .relatedProvision, "第86条第1款第8项。"⟩,
        ⟨enforcementPrincipleRule.reading.source.atPosition 86 "1.9"
          "（九）由于不可抗力的原因，进出境船舶和航空器被迫在未设立海关的地点停泊、降落或者在境内抛掷、起卸货物、物品，无正当理由，不向附近海关报告的；", .relatedProvision, "第86条第1款第9项。"⟩,
        ⟨enforcementPrincipleRule.reading.source.atPosition 86 "1.10"
          "（十）未经海关许可，擅自将海关监管货物开拆、提取、交付、发运、调换、改装、抵押、质押、留置、转让、更换标记、移作他用或者进行其他处置的；", .relatedProvision, "第86条第1款第10项。"⟩,
        ⟨enforcementPrincipleRule.reading.source.atPosition 86 "1.11"
          "（十一）擅自开启或者损毁海关封志的；", .relatedProvision, "第86条第1款第11项。"⟩,
        ⟨enforcementPrincipleRule.reading.source.atPosition 86 "1.12"
          "（十二）经营海关监管货物的运输、储存、加工等业务，有关货物灭失或者有关记录不真实，不能提供正当理由的；", .relatedProvision, "第86条第1款第12项。"⟩,
        ⟨enforcementPrincipleRule.reading.source.atPosition 86 "1.13"
          "（十三）有违反海关监管规定的其他行为的。", .relatedProvision, "第86条第1款第13项。"⟩]
     methods := [.literal]
     conclusion := "第86条列举十二类具体违反海关监管规定行为并设第13项兜底，可裁量处以罚款，有违法所得的强制没收违法所得。"
     scopeNote := "第2项仅覆盖到达时间、停留地点与更换地点三项而遗漏第16条中的驶离时间与装卸时间；第7项另将改驶境内未设关地点纳入处罚。" },
   [.nonCustomsPortMovement, .omittedArrivalStayOrLocationChangeNotice, .untrueDeclaration,
    .refusalOfInspection, .unauthorizedLoadingOrBoarding, .unauthorizedDepartureFromPort,
    .unauthorizedDiversionAbroadOrDomesticNonCustoms, .unauthorizedDomesticTransportOperation,
    .omittedForceMajeureReportWithoutJustification, .unauthorizedDisposalOfSupervisedGoods,
    .unauthorizedSealTampering, .unexplainedLossOrFalseRecordsInCustody,
    .otherRegulatoryViolation]⟩

@[legal_model] def regulatoryViolationTerms :
    LegalModel.EnumerationMapping regulatoryViolations where
  entries :=
    [("不经设立海关的地点进出境", [.nonCustomsPortMovement]),
     ("到达的时间、停留的地点或者更换的地点", [.omittedArrivalStayOrLocationChangeNotice]),
     ("向海关申报不实", [.untrueDeclaration]),
     ("不按照规定接受海关", [.refusalOfInspection]),
     ("擅自装卸进出境货物", [.unauthorizedLoadingOrBoarding]),
     ("擅自驶离", [.unauthorizedDepartureFromPort]),
     ("中途擅自改驶", [.unauthorizedDiversionAbroadOrDomesticNonCustoms]),
     ("擅自兼营或者改营境内运输", [.unauthorizedDomesticTransportOperation]),
     ("无正当理由，不向附近海关报告", [.omittedForceMajeureReportWithoutJustification]),
     ("擅自将海关监管货物开拆", [.unauthorizedDisposalOfSupervisedGoods]),
     ("擅自开启或者损毁海关封志", [.unauthorizedSealTampering]),
     ("有关货物灭失或者有关记录不真实", [.unexplainedLossOrFalseRecordsInCustody]),
     ("违反海关监管规定的其他行为", [.otherRegulatoryViolation])]

/-- 第 86 条处罚触发规则：输出 `(discretionaryFine, mandatoryConfiscationOfIllegalGains)`。 -/
@[legal_model] def regulatoryViolationPenaltyRule :
    LegalModel (RegulatoryViolation → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ regulatoryViolations.reading with
     conclusion := "构成第86条所列任一违规行为时，海关可以处以罚款；若存在违法所得，则必须没收违法所得。"
     scopeNote := "第13项须先核实构成违反海关监管规定的其他行为。"
     externalFacts := ["违规行为类别、行为是否已核实成立、是否存在违法所得。"] },
   fun _v committed hasIllegalGains => (committed, committed.and hasIllegalGains)⟩

theorem art86_regulatoryViolation_iff (v : RegulatoryViolation) (c g : FactStatus) :
    ((regulatoryViolationPenaltyRule.expected v c g).1 = .established ↔ c = .established) ∧
    ((regulatoryViolationPenaltyRule.expected v c g).2 = .established ↔
      c = .established ∧ g = .established) := by
  simp [regulatoryViolationPenaltyRule, FactStatus.and_eq_established_iff]

/-- 第 86 条第 2 项对第 16 条五项事先通知事项的显式罚则覆盖判定：
按第 86 条第 2 项原文，仅覆盖到达时间、停留地点与更换地点三项，未明列第 16 条的“驶离时间”
与“装卸货物、物品时间”。 -/
@[legal_model, legal_non_action] inductive Art16NoticeEventRef where
  | arrivalTime
  | departureTime
  | stayLocation
  | locationChange
  | cargoLoadingUnloadingTime
  deriving DecidableEq, Repr

@[legal_model] def art16NoticeEventRefs : LegalModel (List Art16NoticeEventRef) :=
  ⟨{ source := enforcementPrincipleRule.reading.source.atPosition 16 "1"
       "进出境船舶、火车、航空器到达和驶离时间、停留地点、停留期间更换地点以及装卸货物、物品时间，运输工具负责人或者有关交通运输部门应当事先通知海关。"
     supporting :=
       [⟨enforcementPrincipleRule.reading.source.atPosition 86 "1.2"
          "（二）不将进出境运输工具到达的时间、停留的地点或者更换的地点通知海关的；",
          .relatedProvision, "第86条第1款第2项仅明列到达时间、停留地点或更换地点三项。"⟩]
     methods := [.literal, .systematic]
     conclusion := "对比第16条五项通知义务与第86条第2项三项罚则列举，驶离时间与装卸货物物品时间未直接列于第86条第2项。"
     scopeNote := "用于纯内核证明义务条款与专属罚则条款的列举差集；是否转依第86条第13项兜底留待法学复核。" },
   [.arrivalTime, .departureTime, .stayLocation, .locationChange, .cargoLoadingUnloadingTime]⟩

@[legal_model] def art16NoticeEventRefTerms :
    LegalModel.EnumerationMapping art16NoticeEventRefs where
  entries :=
    [("到达", [.arrivalTime]),
     ("驶离时间", [.departureTime]),
     ("停留地点", [.stayLocation]),
     ("停留期间更换地点", [.locationChange]),
     ("装卸货物、物品时间", [.cargoLoadingUnloadingTime])]

@[legal_model] def art86p2DirectlyPenalizesNoticeRule :
    LegalModel (Art16NoticeEventRef → FactStatus) :=
  ⟨{ art16NoticeEventRefs.reading with
     conclusion := "仅到达时间、停留地点与更换地点直接落入第86条第2项字面范围，驶离时间与装卸时间不在该项字面列举之内。"
     scopeNote := "《海关行政处罚实施条例》第22条第8项亦沿用相同三项列举。"
     externalFacts := ["未履行事先通知的具体事项类别。"] },
   fun
     | .arrivalTime | .stayLocation | .locationChange => .established
     | .departureTime | .cargoLoadingUnloadingTime => .negated⟩

/-- 第 86 条第 2 项 vs 第 16 条义务-罚则列举缺口定理：第 16 条规定的“驶离时间”与
“装卸货物、物品时间”未被第 86 条第 2 项直接列为处罚情形。 -/
theorem art86p2_vs_art16_prior_notice_omission :
    art86p2DirectlyPenalizesNoticeRule.expected .arrivalTime = .established ∧
    art86p2DirectlyPenalizesNoticeRule.expected .departureTime = .negated ∧
    art86p2DirectlyPenalizesNoticeRule.expected .cargoLoadingUnloadingTime = .negated := by
  exact ⟨rfl, rfl, rfl⟩

/-- 对第 16 条全部五项事先通知事项穷尽刻画第 86 条第（二）项直接罚则范围：
到达时间、停留地点、停留期间更换地点三项均直接列入（`.established`），
驶离时间与装卸货物、物品时间两项未直接列入（`.negated`）。不裁断第 86 条第（十三）项兜底适用。 -/
theorem art86p2_direct_penalty_exhaustive (e : Art16NoticeEventRef) :
    (art86p2DirectlyPenalizesNoticeRule.expected e = .established ↔
      e = .arrivalTime ∨ e = .stayLocation ∨ e = .locationChange) ∧
    (art86p2DirectlyPenalizesNoticeRule.expected e = .negated ↔
      e = .departureTime ∨ e = .cargoLoadingUnloadingTime) := by
  cases e <;> decide

theorem art86p2_all_five_notice_items :
    art86p2DirectlyPenalizesNoticeRule.expected .arrivalTime = .established ∧
    art86p2DirectlyPenalizesNoticeRule.expected .stayLocation = .established ∧
    art86p2DirectlyPenalizesNoticeRule.expected .locationChange = .established ∧
    art86p2DirectlyPenalizesNoticeRule.expected .departureTime = .negated ∧
    art86p2DirectlyPenalizesNoticeRule.expected .cargoLoadingUnloadingTime = .negated := by
  decide

/-- 第 86 条第 7 项 vs 第 14 条第 3 款转港改驶目的地区别对照：
前提限定为进出境运输工具正从一个设立海关的地点驶往另一个设立海关的地点中途改驶，
拆开“海关手续是否已办结”（`completedCustomsFormalities`）与“是否经海关批准”（`customsApproved`）
两项独立事实，输出 `(art14p3ExplicitlyBars, art86p7Penalizes)`：
- 第一输出（第 14 条第 3 款明文禁令）：仅针对改驶境外，且仅取决于手续未办结（与 `Conveyances.portMovementRule` 第四分量在同一事实下完全一致）；
- 第二输出（第 86 条第 7 项罚则）：同时涵盖改驶境外与境内未设关地点，且须同时满足手续未办结与未经海关批准。 -/
@[legal_model] def interPortDiversionComparisonRule :
    LegalModel (Bool → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := enforcementPrincipleRule.reading.source.atPosition 86 "1.7"
       "（七）进出境运输工具从一个设立海关的地点驶往另一个设立海关的地点，尚未办结海关手续又未经海关批准，中途擅自改驶境外或者境内未设立海关的地点的；"
     supporting :=
       [⟨enforcementPrincipleRule.reading.source.atPosition 14 "3"
          "进出境运输工具从一个设立海关的地点驶往另一个设立海关的地点的，应当符合海关监管要求，办理海关手续，未办结海关手续的，不得改驶境外。",
          .relatedProvision, "第14条第3款仅明禁未办结海关手续改驶境外。"⟩]
     methods := [.literal, .systematic]
     conclusion := "在两设关地间行驶前提下，拆开手续办结与海关批准两项事实后：未办结手续改驶境外即使批准情况待查亦已触发第14条第3款明文禁令（第86条第7项待查），未经批准时两条均命中；改驶境内未设关地点仅见于第86条第7项罚则而未明写于第14条第3款禁令句。"
     scopeNote := "首参数 `true` 表示改驶境外，`false` 表示改驶境内未设立海关的地点；次参数为 `completedCustomsFormalities`（手续是否办结），末参数为 `customsApproved`（是否经海关批准）。"
     externalFacts := ["改驶方向（境外或境内未设关地）、是否已办结海关手续、是否经海关批准。"] },
   fun divertedAbroad completedCustomsFormalities customsApproved =>
     let art14Bars :=
       if divertedAbroad then completedCustomsFormalities.not else .negated
     let art86Penalizes :=
       completedCustomsFormalities.not.and customsApproved.not
     (art14Bars, art86Penalizes)⟩

/-- 对任意改驶方向、手续办结三态与海关批准三态，全称锁定第 14 条第 3 款与第 86 条第（七）项两个输出。 -/
theorem art86p7_vs_art14p3_diversion_tri_state_iff (abroad : Bool)
    (completedFormalities approved : FactStatus) :
    ((interPortDiversionComparisonRule.expected abroad completedFormalities approved).1 = .established ↔
      abroad = true ∧ completedFormalities = .negated) ∧
    ((interPortDiversionComparisonRule.expected abroad completedFormalities approved).1 = .negated ↔
      abroad = false ∨ completedFormalities = .established) ∧
    ((interPortDiversionComparisonRule.expected abroad completedFormalities approved).1 = .undetermined ↔
      abroad = true ∧ completedFormalities = .undetermined) ∧
    ((interPortDiversionComparisonRule.expected abroad completedFormalities approved).2 = .established ↔
      completedFormalities = .negated ∧ approved = .negated) ∧
    ((interPortDiversionComparisonRule.expected abroad completedFormalities approved).2 = .negated ↔
      completedFormalities = .established ∨ approved = .established) ∧
    ((interPortDiversionComparisonRule.expected abroad completedFormalities approved).2 = .undetermined ↔
      (completedFormalities ≠ .established ∧ approved ≠ .established) ∧
      (completedFormalities = .undetermined ∨ approved = .undetermined)) := by
  cases abroad <;> cases completedFormalities <;> cases approved <;> decide

/-- 在两设关地间行驶（`movingBetweenCustomsPorts = .established`）的同一事实下，
比较函数第一输出与 `Conveyances.portMovementRule` 第 14 条第 3 款改驶境外禁令分量严格一致，
不受批准事实状态影响。 -/
theorem art86p7_aligns_with_art14_portMovement (i : Conveyances.PortMovementInput)
    (approved : FactStatus) (hmove : i.movingBetweenCustomsPorts = .established) :
    (interPortDiversionComparisonRule.expected true i.completedCustomsFormalities approved).1 =
      (Conveyances.portMovementRule.expected i).2.2.2 := by
  simp only [interPortDiversionComparisonRule, Conveyances.portMovementRule, hmove]
  cases i.completedCustomsFormalities <;> rfl

theorem art86p7_vs_art14p3_diversion_asymmetry :
    interPortDiversionComparisonRule.expected true .negated .negated = (.established, .established) ∧
    interPortDiversionComparisonRule.expected true .negated .undetermined = (.established, .undetermined) ∧
    interPortDiversionComparisonRule.expected true .undetermined .negated = (.undetermined, .undetermined) ∧
    interPortDiversionComparisonRule.expected false .negated .negated = (.negated, .established) := by
  decide

/-- 第 87 条海关准予从事有关业务的企业违规阶梯处分：输出 `(orderRectify, discretionaryEscalation)`。 -/
@[legal_model] def approvedEnterpriseSanctionRule :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := enforcementPrincipleRule.reading.source.atPosition 87 "1"
       "海关准予从事有关业务的企业，违反本法有关规定的，由海关责令改正，可以给予警告，暂停其从事有关业务，直至撤销注册。"
     methods := [.literal]
     conclusion := "海关准予从事有关业务的企业违反本法有关规定的，强制责令改正，并可依情节裁量给予警告、暂停业务直至撤销注册。"
     scopeNote := "暂不设固定暂停期限阈值，配套细则见《海关行政处罚实施条例》第26条。"
     externalFacts := ["是否为海关准予从事有关业务的企业、是否违反本法有关规定。"] },
   fun isApprovedEnterprise violatedLaw =>
     let trig := isApprovedEnterprise.and violatedLaw
     (trig, trig)⟩

theorem art87_enterpriseSanction_iff (e v : FactStatus) :
    (approvedEnterpriseSanctionRule.expected e v).1 = .established ↔
      e = .established ∧ v = .established := by
  simp [approvedEnterpriseSanctionRule, FactStatus.and_eq_established_iff]

theorem art87_enterpriseSanction_both_projections_iff (e v : FactStatus) :
    (approvedEnterpriseSanctionRule.expected e v).1 = e.and v ∧
    (approvedEnterpriseSanctionRule.expected e v).2 = e.and v := by
  exact ⟨rfl, rfl⟩

/-- 第 88 条未备案从事报关业务可处以罚款。 -/
@[legal_model] def unfiledBrokeragePenaltyRule :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := enforcementPrincipleRule.reading.source.atPosition 88 "1"
       "未向海关备案从事报关业务的，海关可以处以罚款。"
     methods := [.literal]
     conclusion := "未向海关备案而从事报关业务的，海关可以裁量处以罚款。"
     scopeNote := "与第11条第1款备案义务相衔接。"
     externalFacts := ["是否从事报关业务、是否未向海关备案。"] },
   fun conductingBrokerage filedWithCustoms =>
     conductingBrokerage.and filedWithCustoms.not⟩

theorem art88_unfiledBrokerage_iff (c f : FactStatus) :
    unfiledBrokeragePenaltyRule.expected c f = .established ↔
      c = .established ∧ f = .negated := by
  simp [unfiledBrokeragePenaltyRule, FactStatus.and_eq_established_iff, not_eq_established_iff]

/-- 第 89–90 条报关主体身份区分：报关企业/收发货人 vs 报关人员个人。 -/
@[legal_model, legal_non_action] inductive BrokerageActorKind where
  | brokerageEnterprise
  | consigneeOrConsignor
  | brokeragePersonnel
  deriving DecidableEq, Repr

@[legal_model] def brokerageActorKinds : LegalModel (List BrokerageActorKind) :=
  ⟨{ source := enforcementPrincipleRule.reading.source.atPosition 90 "1"
       "进出口货物收发货人、报关企业向海关工作人员行贿的，由海关禁止其从事报关活动，并处以罚款；构成犯罪的，依法追究刑事责任。"
     supporting :=
       [⟨enforcementPrincipleRule.reading.source.atPosition 89 "1"
          "报关企业非法代理他人报关的，由海关责令改正，处以罚款；情节严重的，禁止其从事报关活动。", .relatedProvision, "第89条第1款报关企业非法代理。"⟩,
        ⟨enforcementPrincipleRule.reading.source.atPosition 89 "2"
          "报关人员非法代理他人报关的，由海关责令改正，处以罚款。", .relatedProvision, "第89条第2款报关人员非法代理。"⟩,
        ⟨enforcementPrincipleRule.reading.source.atPosition 90 "2"
          "报关人员向海关工作人员行贿的，处以罚款；构成犯罪的，依法追究刑事责任。", .relatedProvision, "第90条第2款报关人员行贿。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第89、90条分别针对报关企业、收发货人与报关人员规定非法代理及行贿罚则；其中禁止从事报关活动仅见于企业与收发货人条款，报关人员条款均未规定从业禁止。"
     scopeNote := "反映2021年第六次修正删除报关人员资格许可后的条文不对称，留待法学复核。" },
   [.brokerageEnterprise, .consigneeOrConsignor, .brokeragePersonnel]⟩

@[legal_model] def brokerageActorKindTerms :
    LegalModel.EnumerationMapping brokerageActorKinds where
  entries :=
    [("报关企业", [.brokerageEnterprise]),
     ("进出口货物收发货人", [.consigneeOrConsignor]),
     ("报关人员", [.brokeragePersonnel])]

/-- 第 89 条非法代理罚则：输出 `(orderRectifyAndMandatoryFine, brokerageActivityBan)`。 -/
@[legal_model] def illegalAgencyPenaltyRule :
    LegalModel (BrokerageActorKind → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := enforcementPrincipleRule.reading.source.atPosition 89 "1"
       "报关企业非法代理他人报关的，由海关责令改正，处以罚款；情节严重的，禁止其从事报关活动。"
     supporting :=
       [⟨enforcementPrincipleRule.reading.source.atPosition 89 "2"
          "报关人员非法代理他人报关的，由海关责令改正，处以罚款。", .relatedProvision, "第89条第2款报关人员非法代理无从业禁止。"⟩]
     methods := [.literal]
     conclusion := "报关企业与报关人员非法代理均必责令改正并处以罚款；但情节严重时的禁止从事报关活动仅适用于报关企业。"
     scopeNote := "收发货人非第89条非法代理处罚主体。"
     externalFacts := ["主体类别、是否实施非法代理他人报关、是否情节严重。"] },
   fun actor illegalAgency serious =>
     match actor with
     | .brokerageEnterprise => (illegalAgency, illegalAgency.and serious)
     | .brokeragePersonnel => (illegalAgency, .negated)
     | .consigneeOrConsignor => (.negated, .negated)⟩

theorem art89_illegalAgency_enterprise_iff (a s : FactStatus) :
    ((illegalAgencyPenaltyRule.expected .brokerageEnterprise a s).1 = .established ↔ a = .established) ∧
    ((illegalAgencyPenaltyRule.expected .brokerageEnterprise a s).2 = .established ↔
      a = .established ∧ s = .established) := by
  simp [illegalAgencyPenaltyRule, FactStatus.and_eq_established_iff]

/-- 第 90 条向海关工作人员行贿罚则：输出 `(mandatoryFine, brokerageActivityBan, criminalLiability)`。 -/
@[legal_model] def briberyPenaltyRule :
    LegalModel (BrokerageActorKind → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ brokerageActorKinds.reading with
     conclusion := "收发货人或报关企业向海关工作人员行贿必触发禁止从事报关活动并处罚款；报关人员行贿仅明文规定处以罚款（构成犯罪的均追刑责），未规定禁止从事报关活动。"
     scopeNote := "行贿主体为自然人时是否构成其他法律从业禁止另查刑法及相关法规。"
     externalFacts := ["主体类别、是否向海关工作人员行贿、是否构成犯罪。"] },
   fun actor bribed constitutesCrime =>
     match actor with
     | .brokerageEnterprise | .consigneeOrConsignor =>
       (bribed, bribed, bribed.and constitutesCrime)
     | .brokeragePersonnel =>
       (bribed, .negated, bribed.and constitutesCrime)⟩

theorem art90_bribery_enterprise_iff (b c : FactStatus) :
    ((briberyPenaltyRule.expected .consigneeOrConsignor b c).2.1 = .established ↔ b = .established) ∧
    ((briberyPenaltyRule.expected .consigneeOrConsignor b c).2.2 = .established ↔
      b = .established ∧ c = .established) := by
  simp [briberyPenaltyRule, FactStatus.and_eq_established_iff]

/-- 第 89、90 条企业与报关人员从业禁止不对称定理：
同为情节严重的非法代理或向海关工作人员行贿，报关企业必定（或情节严重时）被禁止从事报关活动，
而报关人员个人按第 89 条第 2 款与第 90 条第 2 款原文均不触发从业禁止。 -/
theorem art89_art90_entity_vs_individual_ban_asymmetry :
    (illegalAgencyPenaltyRule.expected .brokerageEnterprise .established .established).2 = .established ∧
    (illegalAgencyPenaltyRule.expected .brokeragePersonnel .established .established).2 = .negated ∧
    (briberyPenaltyRule.expected .brokerageEnterprise .established .negated).2.1 = .established ∧
    (briberyPenaltyRule.expected .brokeragePersonnel .established .negated).2.1 = .negated := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- 第 91 条进出口侵犯知识产权货物责任：
输出 `(mandatoryConfiscationAndFine, criminalLiability)`。 -/
@[legal_model] def ipInfringementPenaltyRule :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := enforcementPrincipleRule.reading.source.atPosition 91 "1"
       "违反本法规定进出口侵犯中华人民共和国法律、行政法规保护的知识产权的货物的，由海关依法没收侵权货物，并处以罚款；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "进出口侵犯受中国法律行政法规保护知识产权的货物，由海关强制没收侵权货物并处以罚款；构成犯罪的依法追究刑事责任。"
     scopeNote := "仅限受中国法律、行政法规保护的知识产权及货物进出境情形。"
     externalFacts := ["是否违法进出口侵犯受保护知识产权的货物、是否构成犯罪。"] },
   fun infringingImportExport constitutesCrime =>
     (infringingImportExport, infringingImportExport.and constitutesCrime)⟩

theorem art91_ipInfringement_iff (i c : FactStatus) :
    ipInfringementPenaltyRule.expected i c = (.established, .established) ↔
      i = .established ∧ c = .established := by
  simp [ipInfringementPenaltyRule, FactStatus.and_eq_established_iff]

/-! ## 第九十二条至第九十九条：扣留物禁处双读分歧、执行、赔偿与内部追责 -/

/-- 第 92 条第 1 款适用范围双读（回应第 92 条与第 6/61 条规范张力线索）：
- `literalAllLawfulDetentions`：宽泛字面读法，涵盖一切“海关依法扣留”的货物（包括第 60(1)(3)/61(2) 税收扣留）；
- `systematicPunitiveDetentionsOnly`：体系限定读法，仅限于第八章违法/走私调查扣留，不阻断第五章税收抵缴变卖。 -/
@[legal_model, legal_non_action] inductive Art92ScopeReading where
  | literalAllLawfulDetentions
  | systematicPunitiveDetentionsOnly
  deriving DecidableEq, Repr

@[legal_model] def art92ScopeReadings : LegalModel (List Art92ScopeReading) :=
  ⟨{ source := enforcementPrincipleRule.reading.source.atPosition 92 "1"
       "海关依法扣留的货物、物品、运输工具，在人民法院判决或者海关处罚决定作出之前，不得处理。但是，危险品或者鲜活、易腐、易失效等不宜长期保存的货物、物品以及所有人申请先行变卖的货物、物品、运输工具，经直属海关关长或者其授权的隶属海关关长批准，可以先行依法变卖，变卖所得价款由海关保存，并通知其所有人。"
     supporting :=
       [⟨enforcementPrincipleRule.reading.source.atPosition 61 "2"
          "期限届满仍未缴纳税款的，经直属海关关长或者其授权的隶属海关关长批准，海关可以书面通知纳税义务人开户银行或者其他金融机构从其暂停支付的存款中扣缴税款，或者依法变卖所扣留的货物或者其他财产，以变卖所得抵缴税款。",
          .relatedProvision, "第61条第2款授权在无判决或处罚决定时变卖税收保全扣留货物抵缴税款。"⟩,
        ⟨enforcementPrincipleRule.reading.source.atPosition 92 "2"
          "人民法院判决没收或者海关决定没收的走私货物、物品、违法所得、走私运输工具、特制设备，由海关依法统一处理，所得价款和海关决定处以的罚款，全部上缴中央国库。",
          .relatedProvision, "第92条第2款规定没收财物统一处理及价款罚款全部上缴中央国库。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第92条第1款未在字面上将“依法扣留”限定为违章走私扣留，导致其与第60条第1款第3项及第61条第2款无处罚决定即变卖扣留货物抵缴税款存在宽泛字面读法与体系限定读法的显著分歧。"
     scopeNote := "同时完整建模第92条第1款但书（不宜长期保存或所有人申请+关长批准先行变卖）及第2款全部上缴中央国库。" },
   [.literalAllLawfulDetentions, .systematicPunitiveDetentionsOnly]⟩

@[legal_model] def art92ScopeReadingTerms : LegalModel.EnumerationMapping art92ScopeReadings where
  entries :=
    [("海关依法扣留的货物、物品、运输工具", [.literalAllLawfulDetentions]),
     ("在人民法院判决或者海关处罚决定作出之前，不得处理", [.systematicPunitiveDetentionsOnly])]

/-- 第 92 条扣留物处理与罚没上缴输入。 -/
@[legal_model] structure DetainedPropertyInput where
  readingMode : Art92ScopeReading
  isTaxPreservationDetention : FactStatus
  judgmentOrPenaltyDecisionMade : FactStatus
  perishableOrDangerous : FactStatus
  ownerRequestedAdvanceSale : FactStatus
  directorApprovedAdvanceSale : FactStatus
  confiscatedOrFined : FactStatus

/-- 第 92 条两款依次输出：
1. 是否受第 92 条第 1 款“不得处理”禁令阻断（成立表示禁止变卖处理）；
2. 是否满足但书先行变卖条件（危险/鲜活易腐易失效或所有人申请，且经关长批准）；
3. 罚没所得价款及罚款须全部上缴中央国库（第 2 款）。 -/
@[legal_model] def detainedPropertyDisposalRule :
    LegalModel (DetainedPropertyInput → FactStatus × FactStatus × FactStatus) :=
  ⟨{ art92ScopeReadings.reading with
     conclusion := "在判决或处罚决定作出前且无但书先行变卖批准时，违法调查扣留物绝对不得处理；对第五章税收保全扣留物，宽泛字面读法禁止变卖而体系限定读法不予阻断。"
     scopeNote := "先行变卖所得价款由海关保存并通知所有人。"
     externalFacts := ["解释口径、是否属税收保全扣留、是否已有判决或处罚决定、是否属不宜长期保存或所有人申请并获关长批准、是否属没收或罚款收入。"] },
   fun i =>
     let advanceSaleAllowed :=
       (i.perishableOrDangerous.or i.ownerRequestedAdvanceSale).and i.directorApprovedAdvanceSale
     let inScope : FactStatus :=
       match i.readingMode with
       | .literalAllLawfulDetentions => .established
       | .systematicPunitiveDetentionsOnly => i.isTaxPreservationDetention.not
     let disposalBarred :=
       inScope.and (i.judgmentOrPenaltyDecisionMade.not.and advanceSaleAllowed.not)
     (disposalBarred, advanceSaleAllowed, i.confiscatedOrFined)⟩

/-- 第 92 条第 1 款与第 61 条第 2 款税收保全扣留变卖的双读分歧定理
（回应第 92 条与第 6、61 条全部 7 条规范张力线索）：
对非易腐、所有人未申请先行变卖的税收保全扣留货物，在既无人民法院判决也无海关处罚决定时：
- 按第 92 条第 1 款宽泛字面读法，变卖处理被禁止（与第 61 条第 2 款抵缴变卖直接冲突）；
- 按体系限定读法，第 92 条第 1 款仅限违法/走私扣留，不阻断第 61 条第 2 款抵缴变卖。
同时证出对于违法调查扣留的非易腐货物，两种读法一致禁止在判决或处罚决定前处理。 -/
theorem art92_vs_tax_sale_divergence :
    let literalBar (isTax : FactStatus) : Prop :=
      (detainedPropertyDisposalRule.expected
        ⟨.literalAllLawfulDetentions, isTax, .negated, .negated, .negated, .negated, .negated⟩).1 =
        .established
    let systematicBar (isTax : FactStatus) : Prop :=
      (detainedPropertyDisposalRule.expected
        ⟨.systematicPunitiveDetentionsOnly, isTax, .negated, .negated, .negated, .negated, .negated⟩).1 =
        .established
    DisagreeOn (fun isTax => isTax = .established) literalBar systematicBar ∧
    (detainedPropertyDisposalRule.expected
      ⟨.literalAllLawfulDetentions, .negated, .negated, .negated, .negated, .negated, .negated⟩).1 =
      .established ∧
    (detainedPropertyDisposalRule.expected
      ⟨.systematicPunitiveDetentionsOnly, .negated, .negated, .negated, .negated, .negated, .negated⟩).1 =
      .established := by
  refine ⟨⟨.established, rfl, Or.inl ⟨?_, ?_⟩⟩, rfl, rfl⟩ <;> decide

/-- 第 93 条逾期不履行海关处罚决定的强制执行前置输入。 -/
@[legal_model] structure PenaltyEnforcementInput where
  overdueUnperformed : FactStatus
  appliedForReconsideration : FactStatus
  filedCourtLawsuit : FactStatus

/-- 第 93 条：仅当当事人逾期不履行、既未申请复议又未向人民法院起诉时，作出处罚决定的海关
方可保证金抵缴、变价扣留物抵缴或申请法院强制执行。 -/
@[legal_model] def penaltyEnforcementRule : LegalModel (PenaltyEnforcementInput → FactStatus) :=
  ⟨{ source := enforcementPrincipleRule.reading.source.atPosition 93 "1"
       "当事人逾期不履行海关的处罚决定又不申请复议或者向人民法院提起诉讼的，作出处罚决定的海关可以将其保证金抵缴或者将其被扣留的货物、物品、运输工具依法变价抵缴，也可以申请人民法院强制执行。"
     methods := [.literal]
     conclusion := "当事人逾期不履行且未申请复议亦未提起行政诉讼，是海关启动保证金抵缴、变价扣留物或申请法院强制执行的三重合取前提。"
     scopeNote := "复议或诉讼期间是否停止执行另依行政复议法与行政诉讼法核定。"
     externalFacts := ["是否逾期未履行处罚决定、是否已申请行政复议、是否已向人民法院提起诉讼。"] },
   fun i => i.overdueUnperformed.and (i.appliedForReconsideration.not.and i.filedCourtLawsuit.not)⟩

theorem art93_remedy_blocks_enforcement (i : PenaltyEnforcementInput) :
    penaltyEnforcementRule.expected i = .established ↔
      i.overdueUnperformed = .established ∧
      i.appliedForReconsideration = .negated ∧
      i.filedCourtLawsuit = .negated := by
  simp [penaltyEnforcementRule, FactStatus.and_eq_established_iff, not_eq_established_iff]

/-- 第 94 条海关查验损坏被查验货物、物品的实际损失赔偿责任。 -/
@[legal_model] def inspectionDamageCompensationRule :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := enforcementPrincipleRule.reading.source.atPosition 94 "1"
       "海关在查验进出境货物、物品时，损坏被查验的货物、物品的，应当赔偿实际损失。"
     methods := [.literal]
     conclusion := "海关在查验进出境货物、物品过程中造成被查验货物或物品损坏的，应当赔偿实际损失。"
     scopeNote := "赔偿范围为实际损失，不包含间接可得利益；违法扣留赔偿另见第95条。"
     externalFacts := ["是否处于查验进出境货物或物品过程中、是否损坏被查验的货物或物品。"] },
   fun duringInspection damagedGoodsOrArticles => duringInspection.and damagedGoodsOrArticles⟩

theorem art94_inspectionDamage_iff (i d : FactStatus) :
    inspectionDamageCompensationRule.expected i d = .established ↔
      i = .established ∧ d = .established := by
  simp [inspectionDamageCompensationRule, FactStatus.and_eq_established_iff]

/-- 第 95 条海关违法扣留货物、物品、运输工具致损的国家赔偿责任。 -/
@[legal_model] def unlawfulDetentionCompensationRule :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := enforcementPrincipleRule.reading.source.atPosition 95 "1"
       "海关违法扣留货物、物品、运输工具，致使当事人的合法权益受到损失的，应当依法承担赔偿责任。"
     methods := [.literal]
     conclusion := "海关违法扣留货物、物品、运输工具且致使当事人合法权益受损的，应当依法承担赔偿责任。"
     scopeNote := "税收保全不当或未立即解除致损的赔偿另见第61条第3款。"
     externalFacts := ["海关是否违法扣留货物物品或运输工具、是否致使当事人合法权益受到损失。"] },
   fun unlawfulDetention causedLossToLawfulRights =>
     unlawfulDetention.and causedLossToLawfulRights⟩

theorem art95_unlawfulDetention_iff (u l : FactStatus) :
    unlawfulDetentionCompensationRule.expected u l = .established ↔
      u = .established ∧ l = .established := by
  simp [unlawfulDetentionCompensationRule, FactStatus.and_eq_established_iff]

/-- 第 96 条海关工作人员违反第 72 条禁令的行政处分、没收违法所得与刑事追责。 -/
@[legal_model] def staffAccountabilityRule :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := enforcementPrincipleRule.reading.source.atPosition 96 "1"
       "海关工作人员有本法第七十二条所列行为之一的，依法给予行政处分；有违法所得的，依法没收违法所得；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "工作人员实施第72条所列任一行为即触发行政处分，有违法所得的没收违法所得，构成犯罪的依法追刑责。"
     scopeNote := "行政处分具体种类依公务员法及公职人员政务处分法确定。"
     externalFacts := ["是否实施第72条所列行为、是否存在违法所得、是否构成犯罪。"] },
   fun committedArt72 hasIllegalGains constitutesCrime =>
     (committedArt72, committedArt72.and hasIllegalGains, committedArt72.and constitutesCrime)⟩

theorem art96_staffAccountability_iff (a g c : FactStatus) :
    ((staffAccountabilityRule.expected a g c).1 = .established ↔ a = .established) ∧
    ((staffAccountabilityRule.expected a g c).2.1 = .established ↔ a = .established ∧ g = .established) ∧
    ((staffAccountabilityRule.expected a g c).2.2 = .established ↔ a = .established ∧ c = .established) := by
  simp [staffAccountabilityRule, FactStatus.and_eq_established_iff]

/-- 第 97 条海关财政收支违法的审计处理、直接责任人员行政处分与刑事追责。 -/
@[legal_model] def fiscalViolationAccountabilityRule :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := enforcementPrincipleRule.reading.source.atPosition 97 "1"
       "海关的财政收支违反法律、行政法规规定的，由审计机关以及有关部门依照法律、行政法规的规定作出处理；对直接负责的主管人员和其他直接责任人员，依法给予行政处分；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "海关财政收支违反法律法规的，由审计机关及有关部门依法处理，对直接负责的主管人员和其他直接责任人员依法给予行政处分，构成犯罪的追究刑事责任。"
     scopeNote := "与第76条审计监督职权衔接。"
     externalFacts := ["海关财政收支是否违反法律法规、是否构成犯罪。"] },
   fun fiscalViolation constitutesCrime =>
     (fiscalViolation, fiscalViolation, fiscalViolation.and constitutesCrime)⟩

theorem art97_fiscalViolation_iff (f c : FactStatus) :
    ((fiscalViolationAccountabilityRule.expected f c).1 = .established ↔ f = .established) ∧
    ((fiscalViolationAccountabilityRule.expected f c).2.2 = .established ↔
      f = .established ∧ c = .established) := by
  simp [fiscalViolationAccountabilityRule, FactStatus.and_eq_established_iff]

/-- 第 98 条未依法为控告人、检举人、举报人保密的行政处分责任。 -/
@[legal_model] def confidentialityBreachRule :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := enforcementPrincipleRule.reading.source.atPosition 98 "1"
       "未按照本法规定为控告人、检举人、举报人保密的，对直接负责的主管人员和其他直接责任人员，由所在单位或者有关单位依法给予行政处分。"
     methods := [.literal]
     conclusion := "违反第13条第4款或第80条保密义务泄露控告人、检举人、举报人信息的，对直接负责的主管人员和其他直接责任人员依法给予行政处分。"
     scopeNote := "同时触犯刑法泄露秘密类罪名的另依刑法追究。"
     externalFacts := ["主体是否负有本法保密义务、是否未按规定为控告检举举报人保密。"] },
   fun owedConfidentiality breachedDuty => owedConfidentiality.and breachedDuty⟩

theorem art98_confidentialityBreach_iff (o b : FactStatus) :
    confidentialityBreachRule.expected o b = .established ↔ o = .established ∧ b = .established := by
  simp [confidentialityBreachRule, FactStatus.and_eq_established_iff]

/-- 第 99 条调查处理违法案件未依法回避的行政处分责任。 -/
@[legal_model] def recusalFailureRule : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := enforcementPrincipleRule.reading.source.atPosition 99 "1"
       "海关工作人员在调查处理违法案件时，未按照本法规定进行回避的，对直接负责的主管人员和其他直接责任人员，依法给予行政处分。"
     methods := [.literal]
     conclusion := "调查处理违法案件存在第81条法定回避情形而未依法回避的，对直接负责的主管人员和其他直接责任人员依法给予行政处分。"
     scopeNote := "仅判定行政处分触发要件，不自动判定原案行政决定必然无效。"
     externalFacts := ["是否处于调查处理违法案件且触发第81条回避义务、是否未按规定回避。"] },
   fun recusalRequired failedToRecuse => recusalRequired.and failedToRecuse⟩

theorem art99_recusalFailure_iff (r f : FactStatus) :
    recusalFailureRule.expected r f = .established ↔ r = .established ∧ f = .established := by
  simp [recusalFailureRule, FactStatus.and_eq_established_iff]

/-! ## 第一百条至第一百零二条：法定术语界定、经济特区监管授权与原施行日 -/

/-- 第 100 条第 4 款过境、转运与通运货物三类精确法定区分。 -/
@[legal_model, legal_non_action] inductive InternationalThroughCargoKind where
  | transitGoods
  | transshipmentGoods
  | throughGoods
  | notForeignToForeignCargo
  deriving DecidableEq, Repr

attribute [legal_auxiliary "非由境外启运经中国境内继续运往境外的非过转通货物标记"]
  InternationalThroughCargoKind.notForeignToForeignCargo

@[legal_model] def internationalThroughCargoKinds :
    LegalModel (List InternationalThroughCargoKind) :=
  ⟨{ source := enforcementPrincipleRule.reading.source.atPosition 100 "4"
       "过境、转运和通运货物，是指由境外启运、通过中国境内继续运往境外的货物。其中，通过境内陆路运输的，称过境货物；在境内设立海关的地点换装运输工具，而不通过境内陆路运输的，称转运货物；由船舶、航空器载运进境并由原装运输工具载运出境的，称通运货物。"
     supporting :=
       [⟨enforcementPrincipleRule.reading.source.atPosition 100 "2"
          "直属海关，是指直接由海关总署领导，负责管理一定区域范围内的海关业务的海关；隶属海关，是指由直属海关领导，负责办理具体海关业务的海关。",
          .relatedProvision, "第100条第2款界定直属海关与隶属海关。"⟩,
        ⟨enforcementPrincipleRule.reading.source.atPosition 100 "3"
          "进出境运输工具，是指用以载运人员、货物、物品进出境的各种船舶、车辆、航空器和驮畜。",
          .relatedProvision, "第100条第3款界定四类进出境运输工具。"⟩,
        ⟨enforcementPrincipleRule.reading.source.atPosition 100 "5"
          "海关监管货物，是指本法第二十三条所列的进出口货物，过境、转运、通运货物，特定减免税货物，以及暂时进出口货物、保税货物和其他尚未办结海关手续的进出境货物。",
          .relatedProvision, "第100条第5款界定海关监管货物。"⟩,
        ⟨enforcementPrincipleRule.reading.source.atPosition 100 "6"
          "保税货物，是指经海关批准未办理纳税手续进境，在境内储存、加工、装配后复运出境的货物。",
          .relatedProvision, "第100条第6款界定保税货物。"⟩,
        ⟨enforcementPrincipleRule.reading.source.atPosition 100 "7"
          "海关监管区，是指设立海关的港口、车站、机场、国界孔道、国际邮件互换局（交换站）和其他有海关监管业务的场所，以及虽未设立海关，但是经国务院批准的进出境地点。",
          .relatedProvision, "第100条第7款界定海关监管区。"⟩]
     methods := [.literal]
     conclusion := "第100条系统界定直属/隶属海关、四类进出境运输工具、过境/转运/通运货物、海关监管货物、保税货物及海关监管区六大核心法定术语。"
     scopeNote := "按法律术语相对性原则，上述界定作用域严格限定于《海关法》及其配套体系。" },
   [.transitGoods, .transshipmentGoods, .throughGoods]⟩

@[legal_model] def internationalThroughCargoKindTerms :
    LegalModel.EnumerationMapping internationalThroughCargoKinds where
  entries :=
    [("过境货物", [.transitGoods]),
     ("转运货物", [.transshipmentGoods]),
     ("通运货物", [.throughGoods])]

/-- 第 100 条第 4 款：根据“境外启运经境内运往境外 + 境内陆路运输 / 设关地换装 / 船舶航空器原装
进出”四项布尔事实确定唯一法定类别。 -/
@[legal_model] def classifyThroughCargoRule :
    LegalModel (Bool → Bool → Bool → Bool → Option InternationalThroughCargoKind) :=
  ⟨{ internationalThroughCargoKinds.reading with
     conclusion := "境外启运经中国境内继续运往境外的货物：经境内陆路运输为过境货物；不经境内陆路而在设关地换装为转运货物；不经陆路且由船舶航空器原装进出境为通运货物。"
     scopeNote := "同时声称换装与原装或均不满足时返回 none 以防静默错归类。"
     externalFacts := ["是否境外启运经境内运往境外、是否经境内陆路运输、是否在设关地换装运输工具、是否由船舶或航空器原装进出境。"] },
   fun foreignToForeign inlandLandTransport transshippedAtCustomsPort sameVesselOrAircraft =>
     if !foreignToForeign then some .notForeignToForeignCargo
     else if inlandLandTransport then some .transitGoods
     else if transshippedAtCustomsPort && !sameVesselOrAircraft then some .transshipmentGoods
     else if !transshippedAtCustomsPort && sameVesselOrAircraft then some .throughGoods
     else none⟩

theorem art100_throughCargo_partition :
    classifyThroughCargoRule.expected true true false false = some .transitGoods ∧
    classifyThroughCargoRule.expected true false true false = some .transshipmentGoods ∧
    classifyThroughCargoRule.expected true false false true = some .throughGoods ∧
    classifyThroughCargoRule.expected false false false false = some .notForeignToForeignCargo := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- 第 101 条：经济特区等特定地区同境内其他地区之间往来的运输工具、货物、物品监管办法，
专属国务院另行规定。 -/
@[legal_model] def specialZoneDomesticBoundaryRule :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := enforcementPrincipleRule.reading.source.atPosition 101 "1"
       "经济特区等特定地区同境内其他地区之间往来的运输工具、货物、物品的监管办法，由国务院另行规定。"
     methods := [.literal]
     conclusion := "经济特区等特定地区与境内其他地区往来监管办法的制定权专属国务院。"
     scopeNote := "与第34条保税区等特殊监管区域形成衔接。"
     externalFacts := ["是否涉及特定地区与境内其他地区间往来监管办法、制定主体是否为国务院。"] },
   fun isSpecialZoneBoundaryMovement issuedByStateCouncil =>
     isSpecialZoneBoundaryMovement.and issuedByStateCouncil⟩

theorem art101_specialZoneBoundary_iff (m s : FactStatus) :
    specialZoneDomesticBoundaryRule.expected m s = .established ↔
      m = .established ∧ s = .established := by
  simp [specialZoneDomesticBoundaryRule, FactStatus.and_eq_established_iff]

/-- 第 102 条原施行日与 1951 年暂行海关法同时废止规则。
保留历史条文 1987-07-01 原施行日锚点；2021-04-29 第六次修正施行日见版别元数据。 -/
@[legal_model] def historicalCommencementAndRepealRule : LegalModel (Ymd → FactStatus × FactStatus) :=
  ⟨{ source := enforcementPrincipleRule.reading.source.atPosition 102 "1"
       "本法自1987年7月1日起施行。1951年4月18日中央人民政府公布的《中华人民共和国暂行海关法》同时废止。"
     methods := [.literal, .historical]
     conclusion := "自1987年7月1日起，《海关法》原法施行且1951年《中华人民共和国暂行海关法》同时废止；2021年修正文本沿留该历史施行条文，具体修正条款生效日须核对各次修正决定（本版第六次修正于2021-04-29施行）。"
     scopeNote := "仅判定查询公历日是否已达到或晚于1987-07-01原施行及旧法废止日，不据此推定2021修正内容溯及1987年。"
     externalFacts := ["查询公历日期（有效公历日）。"] },
   fun d =>
     if !d.valid then (.undetermined, .undetermined)
     else
       let enacted := FactStatus.ofBool ((⟨1987, 7, 1⟩ : Ymd).le d)
       (enacted, enacted)⟩

theorem art102_historicalCommencement_boundary :
    historicalCommencementAndRepealRule.expected ⟨1987, 6, 30⟩ = (.negated, .negated) ∧
    historicalCommencementAndRepealRule.expected ⟨1987, 7, 1⟩ = (.established, .established) ∧
    historicalCommencementAndRepealRule.expected ⟨2021, 4, 29⟩ = (.established, .established) := by
  exact ⟨by decide, by decide, by decide⟩

-- 条款定位回归检验
example :
    [enforcementPrincipleRule.reading.source, staffProhibitedActs.reading.source,
     staffQualificationRule.reading.source, directorRotationAndReviewRule.reading.source,
     externalOversightRule.reading.source, fiscalAuditSupervisionRule.reading.source,
     superiorCustomsOversightRule.reading.source, internalSupervisionRule.reading.source,
     coreCustomsPosts.reading.source, complaintAndConfidentialityRule.reading.source,
     recusalGrounds.reading.source, smugglingModes.reading.source,
     quasiSmugglingRule.reading.source, smugglingFacilitationRule.reading.source,
     undeclaredExcessSelfUseRule.reading.source, regulatoryViolations.reading.source,
     approvedEnterpriseSanctionRule.reading.source, unfiledBrokeragePenaltyRule.reading.source,
     illegalAgencyPenaltyRule.reading.source, brokerageActorKinds.reading.source,
     ipInfringementPenaltyRule.reading.source, art92ScopeReadings.reading.source,
     penaltyEnforcementRule.reading.source, inspectionDamageCompensationRule.reading.source,
     unlawfulDetentionCompensationRule.reading.source, staffAccountabilityRule.reading.source,
     fiscalViolationAccountabilityRule.reading.source, confidentialityBreachRule.reading.source,
     recusalFailureRule.reading.source, internationalThroughCargoKinds.reading.source,
     specialZoneDomesticBoundaryRule.reading.source,
     historicalCommencementAndRepealRule.reading.source].map
      (fun s => (s.provision.article, s.provision.paragraph)) =
    [(71, "1"), (72, "1"), (73, "4"), (74, "2"), (75, "1"), (76, "1"), (77, "1"), (78, "1"),
     (79, "1"), (80, "1"), (81, "1"), (82, "1"), (83, "1"), (84, "1"), (85, "1"), (86, "1"),
     (87, "1"), (88, "1"), (89, "1"), (90, "1"), (91, "1"), (92, "1"), (93, "1"), (94, "1"),
     (95, "1"), (96, "1"), (97, "1"), (98, "1"), (99, "1"), (100, "4"), (101, "1"), (102, "1")] := by rfl

/-! ## 三态否定与完整刻画补充定理 -/

theorem art71_enforcementPrinciple_negated_iff (i : EnforcementPrincipleInput) :
    enforcementPrincipleRule.expected i = .negated ↔
      i.observesLaw = .negated ∨
      i.safeguardsNationalInterests = .negated ∨
      i.actsWithinStatutoryAuthorityAndProcedure = .negated ∨
      i.acceptsSupervision = .negated := by
  simp [enforcementPrincipleRule, FactStatus.and_eq_negated_iff]

theorem art72_staffProhibition_negated_iff (act : StaffProhibitedAct) (s q : FactStatus) :
    staffProhibitionRule.expected act s q = .negated ↔
      s = .negated ∨ (act = .otherUnlawfulAct ∧ q = .negated) := by
  cases act <;> simp [staffProhibitionRule, FactStatus.and_eq_negated_iff]

theorem art73_staffQualification_tristate_iff (i : StaffQualificationInput) :
    ((staffQualificationRule.expected i).1 = .established ↔
      i.hasProfessionalKnowledgeAndRequirements = .established ∧
      i.recruitedViaOpenExamAndMerit = .established) ∧
    ((staffQualificationRule.expected i).1 = .negated ↔
      i.hasProfessionalKnowledgeAndRequirements = .negated ∨
      i.recruitedViaOpenExamAndMerit = .negated) ∧
    ((staffQualificationRule.expected i).2 = .established ↔
      i.underwentPeriodicTrainingAndExam = .established ∧ i.passedPeriodicExam = .established) ∧
    ((staffQualificationRule.expected i).2 = .negated ↔
      i.underwentPeriodicTrainingAndExam = .negated ∨ i.passedPeriodicExam = .negated) := by
  simp [staffQualificationRule, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem art75_externalOversight_eq (a b : FactStatus) :
    externalOversightRule.expected a b = (a, b) :=
  rfl

theorem art76_auditSupervision_eq (f r : FactStatus) :
    fiscalAuditSupervisionRule.expected f r = (f, r) :=
  rfl

theorem art77_superiorCustomsOversight_tristate_iff (s d : FactStatus) :
    (superiorCustomsOversightRule.expected s d).1 = s ∧
    ((superiorCustomsOversightRule.expected s d).2 = .negated ↔
      s = .negated ∨ d = .negated) := by
  simp [superiorCustomsOversightRule, FactStatus.and_eq_negated_iff]

theorem art78_internalSupervision_negated_iff (e c : FactStatus) :
    internalSupervisionRule.expected e c = .negated ↔
      e = .negated ∨ c = .negated := by
  simp [internalSupervisionRule, FactStatus.and_eq_negated_iff]

theorem art79_separationOfPosts_tristate_iff (p1 p2 : CoreCustomsPost) (d sep : FactStatus) :
    (separationOfPostsRule.expected p1 p2 d sep = .established ↔
      d = .established ∧ (p1 = p2 ∨ sep = .established)) ∧
    (separationOfPostsRule.expected p1 p2 d sep = .negated ↔
      d = .negated ∨ (p1 ≠ p2 ∧ sep = .negated)) := by
  by_cases hp : p1 = p2 <;>
    simp [separationOfPostsRule, hp, FactStatus.and_eq_established_iff,
      FactStatus.and_eq_negated_iff]

theorem art80_complaint_tristate_iff (t c h : FactStatus) :
    (complaintAndConfidentialityRule.expected t c h).1 = t ∧
    ((complaintAndConfidentialityRule.expected t c h).2.1 = .negated ↔
      t = .negated ∨ c = .negated) ∧
    (complaintAndConfidentialityRule.expected t c h).2.2 = h := by
  simp [complaintAndConfidentialityRule, FactStatus.and_eq_negated_iff]

theorem art81_recusal_negated_iff (h : FactStatus) (g : RecusalGround → FactStatus) :
    mandatoryRecusalRule.expected h g = .negated ↔
      h = .negated ∨
      (g .partyOrCloseRelative = .negated ∧
       g .selfOrCloseRelativeHasInterest = .negated ∧
       g .otherRelationshipAffectingFairness = .negated) := by
  simp [mandatoryRecusalRule, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem art82_smugglingLiability_tristate_iff (i : SmugglingInput) :
    ((smugglingLiabilityRule.expected i).isSmuggling = .negated ↔
      i.violatesLawAndEvadesSupervision = .negated ∨
      i.evadesTaxOrProhibitionControl = .negated ∨
      i.modeActCommitted = .negated) ∧
    ((smugglingLiabilityRule.expected i).criminalLiability = .established ↔
      i.violatesLawAndEvadesSupervision = .established ∧
      i.evadesTaxOrProhibitionControl = .established ∧
      i.modeActCommitted = .established ∧
      i.constitutesCrime = .established) ∧
    ((smugglingLiabilityRule.expected i).criminalLiability = .negated ↔
      i.violatesLawAndEvadesSupervision = .negated ∨
      i.evadesTaxOrProhibitionControl = .negated ∨
      i.modeActCommitted = .negated ∨
      i.constitutesCrime = .negated) ∧
    ((smugglingLiabilityRule.expected i).mandatoryConfiscation = .established ↔
      i.violatesLawAndEvadesSupervision = .established ∧
      i.evadesTaxOrProhibitionControl = .established ∧
      i.modeActCommitted = .established ∧
      i.constitutesCrime = .negated) ∧
    ((smugglingLiabilityRule.expected i).mandatoryConfiscation = .negated ↔
      i.violatesLawAndEvadesSupervision = .negated ∨
      i.evadesTaxOrProhibitionControl = .negated ∨
      i.modeActCommitted = .negated ∨
      i.constitutesCrime = .established) ∧
    (smugglingLiabilityRule.expected i).mandatoryFine = .negated ∧
    (smugglingLiabilityRule.expected i).discretionaryFineAllowed =
      (smugglingLiabilityRule.expected i).mandatoryConfiscation := by
  simp [smugglingLiabilityRule, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, and_assoc, or_assoc]

theorem art85_excessSelfUse_tristate_iff (e u n : FactStatus) :
    ((undeclaredExcessSelfUseRule.expected e u n).1 = .negated ↔
      e = .negated ∨ u = .negated ∨ n = .negated) ∧
    (undeclaredExcessSelfUseRule.expected e u n).2.1 =
      (undeclaredExcessSelfUseRule.expected e u n).1 := by
  simp [undeclaredExcessSelfUseRule, FactStatus.and_eq_negated_iff]

theorem art86_regulatoryViolation_negated_iff (v : RegulatoryViolation) (c g : FactStatus) :
    ((regulatoryViolationPenaltyRule.expected v c g).1 = .negated ↔ c = .negated) ∧
    ((regulatoryViolationPenaltyRule.expected v c g).2 = .negated ↔
      c = .negated ∨ g = .negated) := by
  simp [regulatoryViolationPenaltyRule, FactStatus.and_eq_negated_iff]

theorem art88_unfiledBrokerage_negated_iff (c f : FactStatus) :
    unfiledBrokeragePenaltyRule.expected c f = .negated ↔
      c = .negated ∨ f = .established := by
  simp [unfiledBrokeragePenaltyRule, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art89_illegalAgency_tristate_iff (actor : BrokerageActorKind) (a s : FactStatus) :
    ((illegalAgencyPenaltyRule.expected actor a s).1 = .established ↔
      (actor = .brokerageEnterprise ∨ actor = .brokeragePersonnel) ∧ a = .established) ∧
    ((illegalAgencyPenaltyRule.expected actor a s).1 = .negated ↔
      actor = .consigneeOrConsignor ∨ a = .negated) ∧
    ((illegalAgencyPenaltyRule.expected actor a s).2 = .established ↔
      actor = .brokerageEnterprise ∧ a = .established ∧ s = .established) ∧
    ((illegalAgencyPenaltyRule.expected actor a s).2 = .negated ↔
      actor ≠ .brokerageEnterprise ∨ a = .negated ∨ s = .negated) := by
  cases actor <;> cases a <;> cases s <;> decide

theorem art90_bribery_tristate_iff (actor : BrokerageActorKind) (b c : FactStatus) :
    (briberyPenaltyRule.expected actor b c).1 = b ∧
    ((briberyPenaltyRule.expected actor b c).2.1 = .established ↔
      actor ≠ .brokeragePersonnel ∧ b = .established) ∧
    ((briberyPenaltyRule.expected actor b c).2.1 = .negated ↔
      actor = .brokeragePersonnel ∨ b = .negated) ∧
    ((briberyPenaltyRule.expected actor b c).2.2 = .established ↔
      b = .established ∧ c = .established) ∧
    ((briberyPenaltyRule.expected actor b c).2.2 = .negated ↔
      b = .negated ∨ c = .negated) := by
  cases actor <;> cases b <;> cases c <;> decide

theorem art91_ipInfringement_tristate_iff (i c : FactStatus) :
    (ipInfringementPenaltyRule.expected i c).1 = i ∧
    ((ipInfringementPenaltyRule.expected i c).2 = .established ↔
      i = .established ∧ c = .established) ∧
    ((ipInfringementPenaltyRule.expected i c).2 = .negated ↔
      i = .negated ∨ c = .negated) := by
  simp [ipInfringementPenaltyRule, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem art92_detainedPropertyDisposal_tristate_iff (i : DetainedPropertyInput) :
    ((detainedPropertyDisposalRule.expected i).2.1 = .established ↔
      (i.perishableOrDangerous = .established ∨ i.ownerRequestedAdvanceSale = .established) ∧
      i.directorApprovedAdvanceSale = .established) ∧
    ((detainedPropertyDisposalRule.expected i).2.1 = .negated ↔
      (i.perishableOrDangerous = .negated ∧ i.ownerRequestedAdvanceSale = .negated) ∨
      i.directorApprovedAdvanceSale = .negated) ∧
    (detainedPropertyDisposalRule.expected i).2.2 = i.confiscatedOrFined ∧
    ((detainedPropertyDisposalRule.expected i).1 = .established ↔
      (i.readingMode = .literalAllLawfulDetentions ∨
       (i.readingMode = .systematicPunitiveDetentionsOnly ∧
        i.isTaxPreservationDetention = .negated)) ∧
      i.judgmentOrPenaltyDecisionMade = .negated ∧
      ((i.perishableOrDangerous = .negated ∧ i.ownerRequestedAdvanceSale = .negated) ∨
       i.directorApprovedAdvanceSale = .negated)) ∧
    ((detainedPropertyDisposalRule.expected i).1 = .negated ↔
      (i.readingMode = .systematicPunitiveDetentionsOnly ∧
       i.isTaxPreservationDetention = .established) ∨
      i.judgmentOrPenaltyDecisionMade = .established ∨
      ((i.perishableOrDangerous = .established ∨ i.ownerRequestedAdvanceSale = .established) ∧
       i.directorApprovedAdvanceSale = .established)) := by
  cases h : i.readingMode <;>
    simp [detainedPropertyDisposalRule, h, FactStatus.and_eq_established_iff,
      FactStatus.and_eq_negated_iff, FactStatus.or_eq_established_iff,
      FactStatus.or_eq_negated_iff, FactStatus.not_eq_established_iff,
      FactStatus.not_eq_negated_iff]

theorem art93_remedy_blocks_enforcement_negated_iff (i : PenaltyEnforcementInput) :
    penaltyEnforcementRule.expected i = .negated ↔
      i.overdueUnperformed = .negated ∨
      i.appliedForReconsideration = .established ∨
      i.filedCourtLawsuit = .established := by
  simp [penaltyEnforcementRule, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art94_inspectionDamage_negated_iff (i d : FactStatus) :
    inspectionDamageCompensationRule.expected i d = .negated ↔
      i = .negated ∨ d = .negated := by
  simp [inspectionDamageCompensationRule, FactStatus.and_eq_negated_iff]

theorem art95_unlawfulDetention_negated_iff (u l : FactStatus) :
    unlawfulDetentionCompensationRule.expected u l = .negated ↔
      u = .negated ∨ l = .negated := by
  simp [unlawfulDetentionCompensationRule, FactStatus.and_eq_negated_iff]

theorem art96_staffAccountability_negated_iff (a g c : FactStatus) :
    ((staffAccountabilityRule.expected a g c).1 = .negated ↔ a = .negated) ∧
    ((staffAccountabilityRule.expected a g c).2.1 = .negated ↔ a = .negated ∨ g = .negated) ∧
    ((staffAccountabilityRule.expected a g c).2.2 = .negated ↔ a = .negated ∨ c = .negated) := by
  simp [staffAccountabilityRule, FactStatus.and_eq_negated_iff]

theorem art97_fiscalViolation_tristate_iff (f c : FactStatus) :
    (fiscalViolationAccountabilityRule.expected f c).1 = f ∧
    (fiscalViolationAccountabilityRule.expected f c).2.1 = f ∧
    ((fiscalViolationAccountabilityRule.expected f c).2.2 = .negated ↔
      f = .negated ∨ c = .negated) := by
  simp [fiscalViolationAccountabilityRule, FactStatus.and_eq_negated_iff]

theorem art98_confidentialityBreach_negated_iff (o b : FactStatus) :
    confidentialityBreachRule.expected o b = .negated ↔
      o = .negated ∨ b = .negated := by
  simp [confidentialityBreachRule, FactStatus.and_eq_negated_iff]

theorem art99_recusalFailure_negated_iff (r f : FactStatus) :
    recusalFailureRule.expected r f = .negated ↔
      r = .negated ∨ f = .negated := by
  simp [recusalFailureRule, FactStatus.and_eq_negated_iff]

theorem art101_specialZoneBoundary_negated_iff (m s : FactStatus) :
    specialZoneDomesticBoundaryRule.expected m s = .negated ↔
      m = .negated ∨ s = .negated := by
  simp [specialZoneDomesticBoundaryRule, FactStatus.and_eq_negated_iff]

end CnLaw.Semantics.Administrative.CustomsLaw.SupervisionAndLiability
