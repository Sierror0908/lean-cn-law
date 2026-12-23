import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.Interpretation

/-!
# 中华人民共和国渔业法（2025-12-27 修订，2026-05-01 施行）· 监督管理、海警分工、水上当场处罚与追责程序

官方法源：全国人大常委会 2025-12-27 修订通过、2026-05-01 施行文本
（生态环境部公布版 https://www.mee.gov.cn/ywgz/fgbz/fl/202609/t20260908_1165306.shtml，
与仓库固定镜像 `lexifina/china-law@8cfb75cf` `法律/渔业法` 逐字核对一致）。

## 建模范围与阅读导航
本模块覆盖《渔业法》第五章监督管理全部12条（第53—64条）及第六章程序与公职/跨法责任3条（第83、85、86条），共计15条：
1. **第53—55条**：渔业执法机构五项法定检查措施（含鲜活易腐水生生物先行拍卖/变卖处置）、海警机构在机动渔船底拖网禁渔区线外侧海域和特定渔场的执法管辖与措施援用、执法人员**不得少于二人 + 着制式服装 + 出示执法证件或使用专用标志执法船舶**的严格形式门槛；
2. **第56—59条**：船舶进出渔港报告调度与远洋/外籍/载渔获物船舶指定泊位报告、远洋渔船开放口岸出入境与口岸检疫、外籍渔船港口国/沿岸国检查、外籍及载渔获物船舶来华港口装卸批准及**条约认定非法捕捞（IUU）外籍渔船绝对禁止进港**；
3. **第60—64条**：渔业信用记录制度、执法机构及其工作人员不得参与渔业生产经营禁令、渔商船防碰撞协作、渔业/海警协同执法与公众举报处理义务；
4. **第83、85、86条与反隐藏程序边界证明**：
   - 第83条第1款海警机构处罚权与**吊销捕捞许可证必须提请发证机关**的权限切分；
   - **第83条第2款当场处罚程序边界**：第1项对个人500元以下（`50_000`分）、对单位5,000元以下（`500_000`分）明确设上限，而第2项“罚款处罚决定不在水上当场作出，事后难以处罚”**未在条文中设定金额上限**，严格证明在字面读法下大额罚款（例如5万元）亦满足第2项要件，揭示其与《行政处罚法》第51条简易程序限额及第63条大额罚款听证权之间的程序张力（交由法学复核定性）；
   - 第83条第4款水上案件快速办理五要件、第83条第5款水上故意毁灭证据可反驳推定机制（当事人足以推翻即排除推定）；
   - 第85条五项监管人员处分事由与第86条民事/治安/刑事三轨责任衔接。
-/

namespace CnLaw.Semantics.Ecology.Fisheries.FisheriesSupervisionAndEnforcement
open CnLaw CnLaw.Organization

/-! ## 第一部分：执法检查措施、海警分工与双人执法亮证门槛（第53—55条） -/

/-- 第53条第2款明列的五项渔业监督检查措施。 -/
@[legal_model, legal_non_action] inductive InspectionMeasure where
  | onsiteInspection
  | inquiryAndCopyRecords
  | haltAndBoardVessel
  | forbidDepartureOrDirectPort
  | sealAndSeize
  deriving DecidableEq, Repr

@[legal_model] def art53Measures : LegalModel (List InspectionMeasure) :=
  ⟨{ source := .inEdition ⟨"cn_07_004", "2026-05-01"⟩ (.ordinary 53) "2"
        "渔业执法机构依法履行监督检查职责，可以采取下列措施：\n（一）进入渔业生产以及相关活动场所、设施，实施现场检查；\n（二）向有关单位和个人询问情况，查阅、复制有关证书、文件、档案、记录、电子数据等相关资料；\n（三）责令从事渔业生产以及相关活动的船舶停航，实施登临检查或者调查；\n（四）责令涉嫌违法从事渔业生产以及相关活动的船舶禁止离港或者开往指定地点；\n（五）查封涉嫌违法从事渔业生产以及相关活动的场所，查封、扣押涉嫌违法从事渔业生产以及相关活动的船舶、车辆和有关渔具、养殖设施、投入品、水生生物及其制品等。对查封、扣押的鲜活、易腐水生生物及其制品，先行依法拍卖、变卖或者采取其他合理方式处置。"
     supporting :=
       [⟨.inEdition ⟨"cn_07_004", "2026-05-01"⟩ (.ordinary 53) "3"
          "有关单位和个人应当配合渔业执法机构依法履行监督检查职责。",
          .relatedProvision, "第53条第3款相对人配合义务。"⟩]
     methods := [.literal]
     conclusion := "第53条第2款授予现场检查、询问查阅复制、责令停航登临、禁止离港或指港、查封扣押（含鲜活易腐先行处置）五项检查措施。"
     scopeNote := "第4、5项以“涉嫌违法”为法定前提，第1—3项适用于一般依法监督检查。" },
   [.onsiteInspection, .inquiryAndCopyRecords, .haltAndBoardVessel, .forbidDepartureOrDirectPort, .sealAndSeize]⟩

@[legal_model] def art53MeasureMapping : LegalModel.EnumerationMapping art53Measures where
  entries :=
    [("实施现场检查", [.onsiteInspection]),
     ("询问情况，查阅、复制有关证书、文件、档案、记录、电子数据等相关资料", [.inquiryAndCopyRecords]),
     ("责令从事渔业生产以及相关活动的船舶停航，实施登临检查或者调查", [.haltAndBoardVessel]),
     ("禁止离港或者开往指定地点", [.forbidDepartureOrDirectPort]),
     ("查封、扣押", [.sealAndSeize])]

/-- 第53条第2款措施合法性判定：第4、5项额外要求涉嫌违法，鲜活易腐先行处置另需满足鲜活/易腐要件。 -/
@[legal_model] def art53MeasurePermitted (m : InspectionMeasure)
    (lawfulDuty suspectedViolation : FactStatus) : FactStatus :=
  match m with
  | .onsiteInspection | .inquiryAndCopyRecords | .haltAndBoardVessel => lawfulDuty
  | .forbidDepartureOrDirectPort | .sealAndSeize => lawfulDuty.and suspectedViolation

@[legal_model] def art53Model : LegalModel (InspectionMeasure → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art53Measures.reading.source
     supporting := art53Measures.reading.supporting
     methods := [.literal]
     conclusion := "一般检查措施须基于依法履职；禁止离港、指定开往地点与查封扣押须同时具备涉嫌违法要件。"
     scopeNote := "不替代《行政强制法》对查封扣押决定书与期限的一般程序要求。"
     externalFacts := ["执法机构是否依法履职、对象是否涉嫌违法从事渔业生产及相关活动。"] },
   art53MeasurePermitted⟩

theorem art53_coercive_measures_require_suspicion (duty susp : FactStatus) :
    (art53Model.expected .sealAndSeize duty susp = .established ↔ duty = .established ∧ susp = .established) ∧
    (art53Model.expected .forbidDepartureOrDirectPort duty susp = .established ↔ duty = .established ∧ susp = .established) ∧
    (art53Model.expected .onsiteInspection duty susp = .established ↔ duty = .established) :=
  ⟨FactStatus.and_eq_established_iff duty susp, FactStatus.and_eq_established_iff duty susp, Iff.rfl⟩

/-- 第54条：海警机构管辖海域范围及其依法援用第53条全部五项措施的授权。 -/
@[legal_model] def art54CoastGuardModel :
    LegalModel (FactStatus → FactStatus → InspectionMeasure → FactStatus → FactStatus) :=
  ⟨{ source := art53Measures.reading.source.atPosition (.ordinary 54) "1"
        "机动渔船底拖网禁渔区线外侧海域和特定渔业资源渔场的渔业生产作业等活动，由海警机构依照《中华人民共和国海警法》的规定实施监督检查。海警机构依法实施监督检查，可以采取本法第五十三条规定的措施。"
     supporting := [⟨art53Measures.reading.source, .relatedProvision, "海警机构可采取第53条规定的五项措施。"⟩]
     methods := [.literal, .systematic]
     conclusion := "位于机动渔船底拖网禁渔区线外侧海域或特定渔业资源渔场时，由海警机构依海警法实施监督检查并有权采取第53条五项措施。"
     scopeNote := "内陆水域及禁渔区线内侧非特定渔场海域原则上仍归地方渔业执法机构。"
     externalFacts := ["是否在底拖网禁渔区线外侧海域、是否在特定渔业资源渔场、对象是否涉嫌违法。"] },
   fun outsideTrawlLine inSpecificGround m suspectedViolation =>
     let cgJurisdiction := outsideTrawlLine.or inSpecificGround
     art53MeasurePermitted m cgJurisdiction suspectedViolation⟩

theorem art54_coast_guard_jurisdiction_iff (out sp susp : FactStatus) :
    art54CoastGuardModel.expected out sp .sealAndSeize susp = .established ↔
      (out = .established ∨ sp = .established) ∧ susp = .established := by
  change (out.or sp).and susp = .established ↔ _
  cases out <;> cases sp <;> cases susp <;> decide

/-- 第55条：执法人员不得少于二人、着制式服装、出示执法证件（使用专用标志执法船舶即视为表明身份）。 -/
@[legal_model] structure Art55EnforcementFormality where
  officerCount : Nat
  wearingUniform : FactStatus
  showedEnforcementId : FactStatus
  usingMarkedEnforcementVessel : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art55FormalityMet (f : Art55EnforcementFormality) : FactStatus :=
  FactStatus.all
    [FactStatus.ofBool (decide (2 ≤ f.officerCount)),
     f.wearingUniform,
     f.showedEnforcementId.or f.usingMarkedEnforcementVessel]

@[legal_model] def art55Model : LegalModel (Art55EnforcementFormality → FactStatus) :=
  ⟨{ source := art53Measures.reading.source.atPosition (.ordinary 55) "1"
        "渔业执法人员实施监督检查，应当遵守执法规范，不得少于二人，并按照规定着制式服装，出示执法证件。"
     supporting :=
       [⟨art53Measures.reading.source.atPosition (.ordinary 55) "2"
          "渔业执法人员使用标示有专用标志的执法船舶的，即为表明身份。",
          .relatedProvision, "第55条第2款专用标志执法船舶视为表明身份。"⟩]
     methods := [.literal, .systematic]
     conclusion := "渔业执法人员须至少二人、按规定着制式服装，并出示执法证件或使用专用标志执法船舶表明身份。"
     scopeNote := "仅核第55条执法程序外观门槛，使用专用标志船舶不免除“不得少于二人”要求。"
     externalFacts := ["实际执法人员人数、是否按规定着制式服装、是否出示执法证件、是否使用专用标志执法船舶。"] },
   art55FormalityMet⟩

theorem art55_two_officer_threshold_iff (f : Art55EnforcementFormality) :
    art55Model.expected f = .established ↔
      2 ≤ f.officerCount ∧ f.wearingUniform = .established ∧
      (f.showedEnforcementId = .established ∨ f.usingMarkedEnforcementVessel = .established) := by
  change FactStatus.all [FactStatus.ofBool (decide (2 ≤ f.officerCount)), f.wearingUniform,
    f.showedEnforcementId.or f.usingMarkedEnforcementVessel] = .established ↔ _
  have hcnt : FactStatus.ofBool (decide (2 ≤ f.officerCount)) = .established ↔ 2 ≤ f.officerCount := by
    by_cases h : 2 ≤ f.officerCount <;> simp [FactStatus.ofBool, h]
  have hid : f.showedEnforcementId.or f.usingMarkedEnforcementVessel = .established ↔
      f.showedEnforcementId = .established ∨ f.usingMarkedEnforcementVessel = .established := by
    cases f.showedEnforcementId <;> cases f.usingMarkedEnforcementVessel <;> decide
  simp only [FactStatus.all, FactStatus.and_eq_established_iff, and_true, hcnt, hid]

/-! ## 第二部分：进出渔港、远洋口岸与外籍渔船港口国管控（第56—59条） -/

/-- 第56条第2款明列须停靠指定泊位并向港口所在地渔业执法机构报告的三类进港船舶。 -/
@[legal_model, legal_non_action] inductive DesignatedBerthVessel where
  | distantWaterVessel
  | foreignFishingVessel
  | catchCarryingVessel
  | ordinaryDomesticNonCatchVessel
  deriving DecidableEq, Repr

attribute [legal_auxiliary "非远洋、非外籍且未装载渔获物的普通国内渔船（第56条第2款后句仅“鼓励”其指定港口靠泊卸载，非强制指定泊位）"] DesignatedBerthVessel.ordinaryDomesticNonCatchVessel

@[legal_model] def art56MandatoryBerthVessels : LegalModel (List DesignatedBerthVessel) :=
  ⟨{ source := art53Measures.reading.source.atPosition (.ordinary 56) "2"
        "进港停泊的远洋渔业船舶、外国籍渔业船舶以及装载渔获物的相关船舶应当停靠在指定的泊位，并向港口所在地渔业执法机构报告。国家鼓励其他渔业船舶在指定港口靠泊卸载渔获物。"
     supporting :=
       [⟨art53Measures.reading.source.atPosition (.ordinary 56) "1"
          "船舶进出渔港，应当按照有关规定报告并服从调度。",
          .relatedProvision, "第56条第1款普遍进出渔港报告与服从调度义务。"⟩]
     methods := [.literal]
     conclusion := "所有船舶进出渔港须报告并服从调度；远洋渔船、外国籍渔船及装载渔获物的相关船舶进港停泊另负指定泊位靠泊并向所在地渔业执法机构报告之强制义务。"
     scopeNote := "违反第1款报告或拒不服从调度见第74条第3项罚则。" },
   [.distantWaterVessel, .foreignFishingVessel, .catchCarryingVessel]⟩

@[legal_model] def art56VesselMapping : LegalModel.EnumerationMapping art56MandatoryBerthVessels where
  entries :=
    [("远洋渔业船舶", [.distantWaterVessel]),
     ("外国籍渔业船舶", [.foreignFishingVessel]),
     ("装载渔获物的相关船舶", [.catchCarryingVessel])]

@[legal_model] def art56PortComplianceModel :
    LegalModel (DesignatedBerthVessel → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art56MandatoryBerthVessels.reading.source
     supporting := art56MandatoryBerthVessels.reading.supporting
     methods := [.literal]
     conclusion := "三类强制对象除普遍报告与服从调度外，还须停靠指定泊位并向所在地渔业执法机构报告；普通未载渔获国内渔船仅受普遍第1款约束。"
     scopeNote := "仅核第56条第1—2款。"
     externalFacts := ["是否进出港报告、是否服从调度、是否停靠指定泊位、是否向港口所在地渔业执法机构报告。"] },
   fun v reported obeyedDispatch designatedBerth reportedToLocalAgency =>
     let base := reported.and obeyedDispatch
     if art56MandatoryBerthVessels.expected.contains v then
       base.and (designatedBerth.and reportedToLocalAgency)
     else base⟩

theorem art56_berth_obligation_iff (r o b loc : FactStatus) :
    (art56PortComplianceModel.expected .distantWaterVessel r o b loc = .established ↔
      r = .established ∧ o = .established ∧ b = .established ∧ loc = .established) ∧
    (art56PortComplianceModel.expected .ordinaryDomesticNonCatchVessel r o b loc = .established ↔
      r = .established ∧ o = .established) := by
  constructor
  · change (r.and o).and (b.and loc) = .established ↔ _
    simp only [FactStatus.and_eq_established_iff, and_assoc]
  · change r.and o = .established ↔ _
    exact FactStatus.and_eq_established_iff r o

/-- 第57条：远洋渔船口岸出入境与口岸检疫检查。 -/
@[legal_model] def art57DistantWaterExitEntryModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art53Measures.reading.source.atPosition (.ordinary 57) "1"
        "远洋渔业船舶应当从国家对外开放口岸、国务院或者国务院授权的部门批准的口岸出境入境，并按照有关规定接受口岸检疫、检查。"
     methods := [.literal]
     conclusion := "远洋渔船出入境须经国家对外开放口岸或国务院/授权部门批准的口岸，并接受口岸检疫检查。"
     scopeNote := "限远洋渔业船舶出入境管理。"
     externalFacts := ["是否国家对外开放口岸、是否国务院或授权部门批准口岸、是否接受口岸检疫检查。"] },
   fun isOpenPort isApprovedPort acceptedPortInspection =>
     (isOpenPort.or isApprovedPort).and acceptedPortInspection⟩

theorem art57_exit_entry_iff (op ap insp : FactStatus) :
    art57DistantWaterExitEntryModel.expected op ap insp = .established ↔
      (op = .established ∨ ap = .established) ∧ insp = .established := by
  change (op.or ap).and insp = .established ↔ _
  cases op <;> cases ap <;> cases insp <;> decide

/-- 第58条：对外国籍渔船实施港口国、沿岸国监督检查。 -/
@[legal_model] def art58PortCoastalStateModel : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art53Measures.reading.source.atPosition (.ordinary 58) "1"
        "渔业执法机构依照有关法律、行政法规以及中华人民共和国缔结或者参加的条约、协定的规定，对外国籍渔业船舶实施港口国、沿岸国监督检查。"
     methods := [.literal]
     conclusion := "渔业执法机构依法及依条约协定对外国籍渔业船舶行使港口国、沿岸国监督检查权。"
     scopeNote := "涉公海或条约港口国措施协定（PSMA）等适用边界另按条约核实。"
     externalFacts := ["对象是否外国籍渔业船舶、检查是否具备法律法规或条约协定依据。"] },
   fun isForeignVessel hasLegalOrTreatyBasis => isForeignVessel.and hasLegalOrTreatyBasis⟩

theorem art58_port_state_iff (f b : FactStatus) :
    art58PortCoastalStateModel.expected f b = .established ↔ f = .established ∧ b = .established :=
  FactStatus.and_eq_established_iff f b

/-- 第59条：外籍及载渔获物船舶在华港口装卸许可，与被条约认定从事非法捕捞（IUU）外籍渔船绝对禁止进港。 -/
@[legal_model] structure Art59ForeignPortFacts where
  isDesignatedIuuByTreaty : FactStatus
  portAuthorityApproved : FactStatus
  openOrApprovedPort : FactStatus
  acceptedPortInspection : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art59Model : LegalModel (Art59ForeignPortFacts → FactStatus) :=
  ⟨{ source := art53Measures.reading.source.atPosition (.ordinary 59) "1"
        "外国籍渔业船舶以及装载渔获物的相关船舶到中华人民共和国港口装卸渔获物，应当经有关港口主管部门批准，并到国家对外开放口岸、国务院或者国务院授权的部门批准的港口停泊，按照有关规定接受口岸检疫、检查。"
     supporting :=
       [⟨art53Measures.reading.source.atPosition (.ordinary 59) "2"
          "依照中华人民共和国缔结或者参加的条约、协定的规定，被认定为从事非法捕捞活动的外国籍渔业船舶，不得进入中华人民共和国港口。",
          .relatedProvision, "第59条第2款IUU外籍渔船绝对禁止进港。"⟩]
     methods := [.literal, .systematic]
     conclusion := "被条约协定认定从事非法捕捞的外国籍渔船绝对不得进入中国港口（即使形式上取得一般装卸批准亦不得进港）；其余外籍或载渔获船舶须经港口主管部门批准、在开放或批准港口停泊并接受检疫检查。"
     scopeNote := "违反第2款擅自进港的罚则见第82条第2款。"
     externalFacts := ["是否被条约认定为IUU船舶、港口主管部门批准、口岸合规、口岸检疫检查事实。"] },
   fun f =>
     FactStatus.all
       [f.isDesignatedIuuByTreaty.not, f.portAuthorityApproved, f.openOrApprovedPort, f.acceptedPortInspection]⟩

theorem art59_iuu_vessel_always_barred (p o i : FactStatus) :
    art59Model.expected ⟨.established, p, o, i⟩ = .negated := by
  change FactStatus.all [FactStatus.established.not, p, o, i] = .negated
  rfl

/-! ## 第三部分：信用制度、廉政禁止、防碰撞、协同执法与公众举报（第60—64条） -/

@[legal_model] def art60CreditModel : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art53Measures.reading.source.atPosition (.ordinary 60) "1"
        "国务院渔业渔政主管部门应当会同有关部门加强渔业信用体系建设，按照国家有关规定建立信用记录制度。"
     methods := [.literal]
     conclusion := "国务院渔业渔政主管部门会同有关部门按国家规定建立渔业信用记录制度。"
     scopeNote := "信用惩戒范围须严守国家信用管理规定。"
     externalFacts := ["是否由国务院渔业部门会同有关部门建立、是否符合国家有关信用记录规定。"] },
   fun jointEstablished conformsStateRules => jointEstablished.and conformsStateRules⟩

theorem art60_credit_iff (j c : FactStatus) :
    art60CreditModel.expected j c = .established ↔ j = .established ∧ c = .established :=
  FactStatus.and_eq_established_iff j c

@[legal_model] def art61NoBusinessModel : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art53Measures.reading.source.atPosition (.ordinary 61) "1"
        "渔业执法机构及其工作人员不得参与渔业生产经营活动。"
     methods := [.literal]
     conclusion := "渔业执法机构及其工作人员参与渔业生产经营活动即违反第61条禁令（对应第85条第4项处分）。"
     scopeNote := "绝对禁止利益冲突。"
     externalFacts := ["主体是否渔业执法机构或其工作人员、是否参与渔业生产经营活动。"] },
   fun isEnforcementActor engagesInFisheryBusiness => isEnforcementActor.and engagesInFisheryBusiness⟩

theorem art61_conflict_ban_iff (a b : FactStatus) :
    art61NoBusinessModel.expected a b = .established ↔ a = .established ∧ b = .established :=
  FactStatus.and_eq_established_iff a b

@[legal_model] def art62CollisionPreventionModel : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art53Measures.reading.source.atPosition (.ordinary 62) "1"
        "县级以上人民政府渔业渔政主管部门与交通运输主管部门应当按照职责分工，加强协作，共同防范渔业船舶和商船碰撞事故发生，保障相关人员生命财产安全。"
     methods := [.literal]
     conclusion := "县级以上渔业渔政主管部门与交通运输主管部门按职责分工协同防范渔商船碰撞。"
     scopeNote := "双部门协作安全职责。"
     externalFacts := ["渔业主管部门履职协作事实、交通运输主管部门履职协作事实。"] },
   fun fisheriesDeptCoop transportDeptCoop => fisheriesDeptCoop.and transportDeptCoop⟩

theorem art62_collision_iff (f t : FactStatus) :
    art62CollisionPreventionModel.expected f t = .established ↔ f = .established ∧ t = .established :=
  FactStatus.and_eq_established_iff f t

@[legal_model] def art63JointEnforcementModel : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art53Measures.reading.source.atPosition (.ordinary 63) "1"
        "渔业执法机构、海警机构与有关部门、机构根据实际需要建立协同执法机制，加强信息共享和执法配合。"
     methods := [.literal]
     conclusion := "协同执法机制以信息共享与执法配合为核心要素。"
     scopeNote := "按实际需要建立。"
     externalFacts := ["信息共享落实情况、执法配合落实情况。"] },
   fun infoSharing enforcementCoop => infoSharing.and enforcementCoop⟩

theorem art63_joint_enforcement_iff (i c : FactStatus) :
    art63JointEnforcementModel.expected i c = .established ↔ i = .established ∧ c = .established :=
  FactStatus.and_eq_established_iff i c

@[legal_model] def art64ReportHandlingModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art53Measures.reading.source.atPosition (.ordinary 64) "1"
        "任何单位和个人对违反本法的行为，有权向渔业执法机构或者海警机构举报。接到举报的机构应当及时依法处理。"
     methods := [.literal]
     conclusion := "举报向渔业执法机构或海警机构任一提出均有效，接报机构负有及时依法处理义务（不查处见第85条第3项）。"
     scopeNote := "双通道举报受理。"
     externalFacts := ["是否向渔业执法机构举报、是否向海警机构举报、接报机构是否及时依法处理。"] },
   fun toFisheries toCoastGuard timelyHandled =>
     (toFisheries.or toCoastGuard).and timelyHandled⟩

theorem art64_report_handling_iff (f cg h : FactStatus) :
    art64ReportHandlingModel.expected f cg h = .established ↔
      (f = .established ∨ cg = .established) ∧ h = .established := by
  change (f.or cg).and h = .established ↔ _
  cases f <;> cases cg <;> cases h <;> decide

/-! ## 第四部分：第83条处罚权限、水上当场处罚无上限张力、快速办理与毁证推定（第83、85、86条） -/

/-- 第83条第1款处罚决定主体及吊销捕捞许可证之权限切分。 -/
@[legal_model, legal_non_action] inductive PenaltyDecidingBody where
  | fisheriesEnforcementAgency
  | coastGuardAgency
  | licenseIssuingOrgan
  deriving DecidableEq, Repr

@[legal_model] def art83DecidingBodies : LegalModel (List PenaltyDecidingBody) :=
  ⟨{ source := art53Measures.reading.source.atPosition (.ordinary 83) "1"
        "除本法另有规定外，本法规定的行政处罚由渔业执法机构作出决定；海警机构依法进行渔业执法的行政处罚，由海警机构作出决定，需要吊销捕捞许可证的，提请发证机关吊销。"
     methods := [.literal]
     conclusion := "一般处罚由渔业执法机构决定；海警机构在海警渔业执法范围内作出处罚，但不得自行吊销捕捞许可证，须提请发证机关吊销。"
     scopeNote := "严格区分一般行政处罚决定权与吊销捕捞许可证专有决定权。" },
   [.fisheriesEnforcementAgency, .coastGuardAgency, .licenseIssuingOrgan]⟩

@[legal_model] def art83BodyMapping : LegalModel.EnumerationMapping art83DecidingBodies where
  entries :=
    [("渔业执法机构", [.fisheriesEnforcementAgency]),
     ("海警机构", [.coastGuardAgency]),
     ("发证机关", [.licenseIssuingOrgan])]

/-- 第83条第1款：海警执法案件中拟作出吊销捕捞许可证决定时，海警机构不能直接吊销，须由发证机关吊销。 -/
@[legal_model] def art83CoastGuardCanDirectlyRevoke (body : PenaltyDecidingBody)
    (isCoastGuardCase needsLicenseRevocation : Bool) : Bool :=
  if isCoastGuardCase && needsLicenseRevocation then
    body == .licenseIssuingOrgan
  else if isCoastGuardCase then
    body == .coastGuardAgency
  else
    body == .fisheriesEnforcementAgency

@[legal_model] def art83CompetenceModel : LegalModel (PenaltyDecidingBody → Bool → Bool → Bool) :=
  ⟨{ source := art83DecidingBodies.reading.source
     methods := [.literal]
     conclusion := "海警执法涉吊销捕捞许可证时，仅发证机关有权作出吊销决定，海警机构无权直接吊销。"
     scopeNote := "除本法另有规定外的一般权限分配。" },
   art83CoastGuardCanDirectlyRevoke⟩

theorem art83_coast_guard_cannot_directly_revoke_license :
    art83CompetenceModel.expected .coastGuardAgency true false = true ∧
    art83CompetenceModel.expected .coastGuardAgency true true = false ∧
    art83CompetenceModel.expected .licenseIssuingOrgan true true = true ∧
    (∀ (b : PenaltyDecidingBody) (isCg needsRev : Bool),
      art83CompetenceModel.expected b isCg needsRev = true ↔
        if isCg && needsRev then b = .licenseIssuingOrgan
        else if isCg then b = .coastGuardAgency
        else b = .fisheriesEnforcementAgency) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro b isCg needsRev
  cases b <;> cases isCg <;> cases needsRev <;> decide

/-- 第83条第2款当场处罚相对人类型。 -/
@[legal_model, legal_non_action] inductive OnTheSpotSubject where
  | individual
  | unit
  deriving DecidableEq, Repr

@[legal_model] def art83Subjects : LegalModel (List OnTheSpotSubject) :=
  ⟨{ source := art53Measures.reading.source.atPosition (.ordinary 83) "2.1"
        "（一）对个人处五百元以下的罚款、对单位处五千元以下的罚款；"
     methods := [.literal]
     conclusion := "第83条第2款第1项区分个人（500元以下）与单位（5000元以下）两档当场罚款上限。"
     scopeNote := "高于《行政处罚法》第51条一般限额（个人200元、单位3000元），属新法特别法规定。" },
   [.individual, .unit]⟩

@[legal_model] def art83SubjectMapping : LegalModel.EnumerationMapping art83Subjects where
  entries := [("个人", [.individual]), ("单位", [.unit])]

/-- 第83条第2款、第3款当场处罚合法性（严格忠实于法条字面，且正额罚款要求 `0 < fineFen` 覆及全部两项分支）：
- `factsConclusive`：违法事实确凿；
- `0 < fineFen`：作出罚款处罚决定须为正额罚款，0分一律不得进入当场罚款程序；
- 第1项：个人 `0 < fineFen ≤ 50_000`（500元）或单位 `0 < fineFen ≤ 500_000`（5,000元）；
- 第2项：`atSeaHardToPenalizeLater`（不在水上当场作出，事后难以处罚）——法条字面未设金额上限，但仍须拟罚正额（`0 < fineFen`）。 -/
@[legal_model] def art83OnTheSpotEligible (factsConclusive : FactStatus) (subj : OnTheSpotSubject)
    (fineFen : Nat) (atSeaHardToPenalizeLater : FactStatus) : FactStatus :=
  let positiveFine : FactStatus := FactStatus.ofBool (decide (0 < fineFen))
  let item1Ok : Bool :=
    match subj with
    | .individual => decide (0 < fineFen ∧ fineFen ≤ 50_000)
    | .unit => decide (0 < fineFen ∧ fineFen ≤ 500_000)
  factsConclusive.and (positiveFine.and ((FactStatus.ofBool item1Ok).or atSeaHardToPenalizeLater))

@[legal_model] def art83OnTheSpotModel :
    LegalModel (FactStatus → OnTheSpotSubject → Nat → FactStatus → FactStatus) :=
  ⟨{ source := art53Measures.reading.source.atPosition (.ordinary 83) "2"
        "违法事实确凿，并有下列情形之一的，渔业执法人员可以当场作出处罚决定：\n（一）对个人处五百元以下的罚款、对单位处五千元以下的罚款；\n（二）罚款处罚决定不在水上当场作出，事后难以处罚。"
     supporting :=
       [⟨art53Measures.reading.source.atPosition (.ordinary 83) "3"
          "当场作出的处罚决定，应当及时报所属渔业执法机构或者海警机构备案。",
          .relatedProvision, "第83条第3款当场处罚事后备案义务。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第1项限定个人正额至500元（50000分）、单位正额至5000元（500000分）；第2项“不在水上当场作出，事后难以处罚”免除小额上限，但两支均须违法事实确凿且拟罚正额（0分一律拦截）。"
     scopeNote := "显性揭示第83条第2款第2项在字面文义上允许水上当场作出大额正额罚款决定，与《行政处罚法》第51条简易程序限额及第63条较大数额罚款听证权之间的衔接张力，留待法学复核定性。"
     assumptions := ["金额以整数分（Nat）计，1元 = 100分，正额罚款条件 `0 < fineFen` 统一覆及第1项与第2项。"]
     externalFacts := ["违法事实是否确凿、拟处正额罚款数额及是否属不在水上当场作出事后难以处罚情形。"] },
   art83OnTheSpotEligible⟩

/-- 反隐藏程序边界与正额门禁全称定理（第83条第2款）：
1. 任意主体、事实状态及金额的完整肯定充要式：须事实确凿、拟罚正额（`0 < n`），且满足第1项小额上限或第2项水上事后难罚；
2. 0分在任意主体及水上事后难罚成立时亦恒为 `.negated`（绝不允许零元进入当场罚款程序）；
3. 1分及两上限（个人 50_000 分、单位 500_000 分）均通过；超1分（50_001 / 500_001）及任意正额大额罚款仅在水上事后难罚且事实确凿时通过。 -/
theorem art83_on_the_spot_cap_and_uncapped_at_sea_item2
    (fc : FactStatus) (subj : OnTheSpotSubject) (n : Nat) (atSea : FactStatus) :
    (art83OnTheSpotModel.expected fc subj n atSea = .established ↔
      fc = .established ∧ 0 < n ∧
      ((match subj with | .individual => n ≤ 50_000 | .unit => n ≤ 500_000) ∨
       atSea = .established)) ∧
    art83OnTheSpotModel.expected .established .individual 0 .established = .negated ∧
    art83OnTheSpotModel.expected .established .unit 0 .established = .negated ∧
    art83OnTheSpotModel.expected .established .individual 1 .negated = .established ∧
    art83OnTheSpotModel.expected .established .unit 1 .negated = .established ∧
    art83OnTheSpotModel.expected .established .individual 50_000 .negated = .established ∧
    art83OnTheSpotModel.expected .established .individual 50_001 .negated = .negated ∧
    art83OnTheSpotModel.expected .established .individual 50_001 .established = .established ∧
    art83OnTheSpotModel.expected .established .unit 500_000 .negated = .established ∧
    art83OnTheSpotModel.expected .established .unit 500_001 .negated = .negated ∧
    art83OnTheSpotModel.expected .established .unit 500_001 .established = .established := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  cases subj
  · by_cases hPos : 0 < n <;> by_cases hCap : n ≤ 50_000 <;>
      cases fc <;> cases atSea <;>
      simp [art83OnTheSpotModel, art83OnTheSpotEligible, hPos, hCap,
        FactStatus.ofBool, FactStatus.and, FactStatus.or]
  · by_cases hPos : 0 < n <;> by_cases hCap : n ≤ 500_000 <;>
      cases fc <;> cases atSea <;>
      simp [art83OnTheSpotModel, art83OnTheSpotEligible, hPos, hCap,
        FactStatus.ofBool, FactStatus.and, FactStatus.or]

/-- 第83条第4款快速办理与第5款水上毁灭证据可反驳推定。 -/
@[legal_model] def art83FastTrackAndPresumptionModel :
    LegalModel ((FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) ×
      (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus)) :=
  ⟨{ source := art53Measures.reading.source.atPosition (.ordinary 83) "4"
        "对不适用当场处罚，但事实清楚，当事人自愿认错认罚，且对违法事实和法律适用没有异议的水上案件，经当事人书面同意后，可以通过简化取证方式和审核审批手续等措施快速办理。"
     supporting :=
       [⟨art53Measures.reading.source.atPosition (.ordinary 83) "5"
          "有证据证明当事人在水上实施将物品倒入水中等故意毁灭证据的行为，给渔业执法举证造成困难的，可以结合其他证据，推定有关违法事实成立，但是当事人有证据足以推翻的除外。",
          .relatedProvision, "第83条第5款水上故意毁灭证据可反驳推定。"⟩]
     methods := [.literal]
     conclusion := "快速办理（限水上案件）须满足不适用当场处罚、事实清楚、自愿认错认罚、无事实和法律异议、当事人书面同意五项合取；水上毁证推定须有毁证证据、致举证困难、结合其他证据且当事人无足以推翻之反证。"
     scopeNote := "第4款快速办理以水上案件为外部适用前提，缺当事人书面同意即不得适用；第5款当事人提出足以推翻之反证时，推定即告排除。"
     externalFacts := ["是否水上案件、快速办理五项条件（含当事人书面同意）及水上故意毁证、举证困难、其他佐证、当事人反证事实。"] },
   (fun notOnTheSpot factsClear voluntaryAdmit noDispute writtenConsent =>
      FactStatus.all [notOnTheSpot, factsClear, voluntaryAdmit, noDispute, writtenConsent],
    fun spoliationEvidence proofDifficulty otherEvidence partyRebuttal =>
      FactStatus.all [spoliationEvidence, proofDifficulty, otherEvidence, partyRebuttal.not])⟩

/-- 第83条第4款快速办理五要件（含书面同意）与第5款水上毁证可反驳推定双投影全称定理。 -/
theorem art83_spoliation_presumption_rebuttable
    (nOts fc va nd wc sp diff oth reb : FactStatus) :
    (art83FastTrackAndPresumptionModel.expected.1 nOts fc va nd wc = .established ↔
      nOts = .established ∧ fc = .established ∧ va = .established ∧
      nd = .established ∧ wc = .established) ∧
    art83FastTrackAndPresumptionModel.expected.1 .established .established .established .established .negated =
      .negated ∧
    (art83FastTrackAndPresumptionModel.expected.2 sp diff oth reb = .established ↔
      sp = .established ∧ diff = .established ∧ oth = .established ∧ reb = .negated) := by
  refine ⟨?_, rfl, ?_⟩
  · change FactStatus.all [nOts, fc, va, nd, wc] = .established ↔ _
    simp only [FactStatus.all, FactStatus.and_eq_established_iff, and_true]
  · change FactStatus.all [sp, diff, oth, reb.not] = .established ↔ _
    have hr : reb.not = .established ↔ reb = .negated := by cases reb <;> decide
    simp only [FactStatus.all, FactStatus.and_eq_established_iff, and_true, hr]

/-- 第85条明列的五项公职人员处分事由。 -/
@[legal_model, legal_non_action] inductive Art85MisconductGround where
  | unqualifiedLicenseGrant
  | omittedOrderOrPenalty
  | uninvestigatedViolationOrReport
  | businessParticipation
  | otherAbuseNeglectMalpractice
  deriving DecidableEq, Repr

@[legal_model] def art85Grounds : LegalModel (List Art85MisconductGround) :=
  ⟨{ source := art53Measures.reading.source.atPosition (.ordinary 85) "1"
        "县级以上人民政府渔业渔政主管部门等有关部门及其工作人员违反本法规定，有下列情形之一的，对负有责任的领导人员和直接责任人员，依法给予处分：\n（一）不符合行政许可条件准予行政许可；\n（二）依法应当作出责令改正、行政处罚等决定而未作出；\n（三）发现违法行为或者接到举报不依法查处；\n（四）参与渔业生产经营活动；\n（五）其他滥用职权、玩忽职守、徇私舞弊的行为。"
     methods := [.literal]
     conclusion := "第85条列明五项公职人员违法履职或参与经营的依法处分事由。"
     scopeNote := "处分对象为负有责任的领导人员和直接责任人员。" },
   [.unqualifiedLicenseGrant, .omittedOrderOrPenalty, .uninvestigatedViolationOrReport,
    .businessParticipation, .otherAbuseNeglectMalpractice]⟩

@[legal_model] def art85GroundMapping : LegalModel.EnumerationMapping art85Grounds where
  entries :=
    [("不符合行政许可条件准予行政许可", [.unqualifiedLicenseGrant]),
     ("依法应当作出责令改正、行政处罚等决定而未作出", [.omittedOrderOrPenalty]),
     ("发现违法行为或者接到举报不依法查处", [.uninvestigatedViolationOrReport]),
     ("参与渔业生产经营活动", [.businessParticipation]),
     ("其他滥用职权、玩忽职守、徇私舞弊的行为", [.otherAbuseNeglectMalpractice])]

@[legal_model] def art85Model : LegalModel ((Art85MisconductGround → FactStatus) → FactStatus) :=
  ⟨{ source := art85Grounds.reading.source
     methods := [.literal]
     conclusion := "具备第85条五项情形之一即触发依法给予处分责任。"
     scopeNote := "具体处分种类依公职人员政务处分法或公务员法确定。"
     externalFacts := ["监管部门及工作人员五项失职或违规行为事实。"] },
   fun g =>
     ((((g .unqualifiedLicenseGrant).or (g .omittedOrderOrPenalty)).or
       (g .uninvestigatedViolationOrReport)).or (g .businessParticipation)).or
       (g .otherAbuseNeglectMalpractice)⟩

theorem art85_discipline_iff (g : Art85MisconductGround → FactStatus) :
    art85Model.expected g = .established ↔
      g .unqualifiedLicenseGrant = .established ∨ g .omittedOrderOrPenalty = .established ∨
      g .uninvestigatedViolationOrReport = .established ∨ g .businessParticipation = .established ∨
      g .otherAbuseNeglectMalpractice = .established := by
  change ((((g .unqualifiedLicenseGrant).or (g .omittedOrderOrPenalty)).or
    (g .uninvestigatedViolationOrReport)).or (g .businessParticipation)).or
    (g .otherAbuseNeglectMalpractice) = .established ↔ _
  cases g .unqualifiedLicenseGrant <;> cases g .omittedOrderOrPenalty <;>
    cases g .uninvestigatedViolationOrReport <;> cases g .businessParticipation <;>
    cases g .otherAbuseNeglectMalpractice <;> decide

/-- 第86条：民事赔偿、治安管理处罚与刑事责任三轨并行衔接。 -/
@[legal_model] def art86ParallelLiabilityModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := art53Measures.reading.source.atPosition (.ordinary 86) "1"
        "违反本法规定，造成他人损害的，依法承担民事责任；构成违反治安管理行为的，依法给予治安管理处罚；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "违反本法时，造成他人损害担民事责任、构成违反治安管理给治安处罚、构成犯罪追刑责，三项责任各自独立判定。"
     scopeNote := "行政处罚不免除民事赔偿或刑事追责。"
     externalFacts := ["是否违反本法、是否造成他人损害、是否构成违反治安管理行为、是否构成犯罪。"] },
   fun violated causedHarm publicSecurityOffense crime =>
     (violated.and causedHarm, violated.and publicSecurityOffense, violated.and crime)⟩

theorem art86_three_tracks_iff (v h ps cr : FactStatus) :
    ((art86ParallelLiabilityModel.expected v h ps cr).1 = .established ↔ v = .established ∧ h = .established) ∧
    ((art86ParallelLiabilityModel.expected v h ps cr).2.1 = .established ↔ v = .established ∧ ps = .established) ∧
    ((art86ParallelLiabilityModel.expected v h ps cr).2.2 = .established ↔ v = .established ∧ cr = .established) :=
  ⟨FactStatus.and_eq_established_iff v h,
   FactStatus.and_eq_established_iff v ps,
   FactStatus.and_eq_established_iff v cr⟩

end CnLaw.Semantics.Ecology.Fisheries.FisheriesSupervisionAndEnforcement
