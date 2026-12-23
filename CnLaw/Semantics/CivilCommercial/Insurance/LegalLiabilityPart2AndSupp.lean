import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.CivilCommercial.Insurance.Common

/-!
# 《中华人民共和国保险法》第七章法律责任（下）与第八章附则（第171至185条）

- **正式法名**：《中华人民共和国保险法》（全国目录 `cn_03_010`）
- **版本与施行**：2015 年 4 月 24 日第三次修正并施行（逐字核对固定镜像
  `lexifina/china-law@8cfb75cfc5/法律/保险法`，共 15 条，全部属于未覆盖目标条款）。
- **已建模条款**（15 条）：
  - 第七章法律责任后半部（第 171 至 179 条）：第 171 条单位违法直接责任人员双罚（警告 + 1 万–10 万元 + 情节严重撤销任职资格）、
    第 172 条个人代理人违规（一般警告并可处 2 万元以下 vs 情节严重必处 2 万–10 万元，含 2 万元端点精确重叠见证）、
    第 173 条外国保险机构擅设代表机构（5 万–30 万元）与代表机构违规经营（20 万元分界 1–5 倍与 20 万–100 万元及撤换首席代表/撤销机构）、
    第 174 条尚不构成犯罪的保险诈骗三情形及鉴定评估证明人故意出具虚假证明协助处罚、
    第 175 条民事损害赔偿责任、第 176 条非暴力威胁拒绝阻碍检查之治安管理处罚、
    第 177 条情节严重一定期限直至终身禁入保险业、第 178 条监管人员七项失职处分事由（含明列词表映射）、
    第 179 条构成犯罪依法追究刑事责任；
  - 第八章附则（第 180 至 185 条）：第 180 条保险行业协会强制入会（保险公司）与自愿入会（代理人/经纪人/公估机构）不对称、
    第 181 条其他法定保险组织商业保险准用、第 182 条海上保险海商法优先与本法补充适用、
    第 183 条外资保险公司与外国保险公司分公司适用及特别法例外、第 184 条农业保险另行规定与强制保险特别法优先、
    第 185 条 2009 年 10 月 1 日历史施行条款（忠实保留 2015 年修正版留存原文，不推定版别切换）。
-/

namespace CnLaw.Semantics.CivilCommercial.InsuranceLawDisjoint.LegalLiabilityPart2AndSupp

open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.LegalModel CnLaw.Interpretation
open CnLaw.Semantics.CivilCommercial.InsuranceLawDisjoint

/-- 第171条：保险公司/资管/专业代理/经纪人违反本法时，对直接负责主管人员和其他直接责任人员双罚。 -/
@[legal_model] structure Art171Facts where
  entityCommittedArts160To170Violation : FactStatus
  targetIsDirectlyResponsiblePersonnel : FactStatus
  seriousCircumstances : FactStatus
  imposedFineFen : Option Nat
  deriving DecidableEq, Repr

@[legal_model] structure Art171Outcome where
  warningAndFineWithin10kTo100k : FactStatus
  qualificationRevocationTriggered : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art171ResponsiblePersonnelPenalty : LegalModel (Art171Facts → Art171Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 171) "1"
      "保险公司、保险资产管理公司、保险专业代理机构、保险经纪人违反本法规定的，保险监督管理机构除分别依照本法第一百六十条至第一百七十条的规定对该单位给予处罚外，对其直接负责的主管人员和其他直接责任人员给予警告，并处一万元以上十万元以下的罚款；情节严重的，撤销任职资格。")
    "四类持牌机构违反本法应依第160至170条处罚单位时，对其直接负责主管人员及其他直接责任人员并处警告和1万至10万元罚款；情节严重的，撤销任职资格。"
    "注意本条单位主体为保险公司、资管公司、专业代理机构与经纪人，不含无证非法主体（第158、159条）。"
    (fun f =>
      let base := f.entityCommittedArts160To170Violation.and f.targetIsDirectlyResponsiblePersonnel
      ⟨base.and (optNatInRangeStatus f.imposedFineFen 1000000 10000000),
       base.and f.seriousCircumstances⟩)
    (externalFacts := ["单位是否构成第160至170条违法、个人是否直接责任人员、是否情节严重及拟处罚款（分）"])

theorem art171_responsible_personnel_full_spec (f : Art171Facts) :
    ((art171ResponsiblePersonnelPenalty.expected f).warningAndFineWithin10kTo100k = .established ↔
      f.entityCommittedArts160To170Violation = .established ∧
      f.targetIsDirectlyResponsiblePersonnel = .established ∧
      ∃ fine, f.imposedFineFen = some fine ∧ 1000000 ≤ fine ∧ fine ≤ 10000000) ∧
    ((art171ResponsiblePersonnelPenalty.expected f).warningAndFineWithin10kTo100k = .negated ↔
      f.entityCommittedArts160To170Violation = .negated ∨
      f.targetIsDirectlyResponsiblePersonnel = .negated ∨
      ∃ fine, f.imposedFineFen = some fine ∧ ¬ (1000000 ≤ fine ∧ fine ≤ 10000000)) ∧
    ((art171ResponsiblePersonnelPenalty.expected f).qualificationRevocationTriggered = .established ↔
      f.entityCommittedArts160To170Violation = .established ∧
      f.targetIsDirectlyResponsiblePersonnel = .established ∧
      f.seriousCircumstances = .established) ∧
    ((art171ResponsiblePersonnelPenalty.expected f).qualificationRevocationTriggered = .negated ↔
      f.entityCommittedArts160To170Violation = .negated ∨
      f.targetIsDirectlyResponsiblePersonnel = .negated ∨
      f.seriousCircumstances = .negated) := by
  simp [art171ResponsiblePersonnelPenalty, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, optNatInRangeStatus_est, optNatInRangeStatus_neg, and_assoc, or_assoc]

/-- 第172条：个人保险代理人违法处罚（一般：警告并可处2万元以下；情节严重：必处2万–10万元）。 -/
@[legal_model] structure Art172Facts where
  individualAgentViolatedLaw : FactStatus
  seriousCircumstances : FactStatus
  imposedFineFen : Option Nat
  deriving DecidableEq, Repr

@[legal_model] structure Art172Outcome where
  warningTriggered : FactStatus
  ordinaryFineWithin0To20k : FactStatus
  seriousFineWithin20kTo100k : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art172IndividualAgentPenalty : LegalModel (Art172Facts → Art172Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 172) "1"
      "个人保险代理人违反本法规定的，由保险监督管理机构给予警告，可以并处二万元以下的罚款；情节严重的，处二万元以上十万元以下的罚款。")
    "个人保险代理人违法的：一般情形给予警告且可并处不超过2万元（`≤ 2_000_000`分）罚款；情节严重情形必处2万至10万元罚款。"
    "2万元（`2_000_000`分）端点同时满足一般档“二万元以下”与严重档“二万元以上”，但一般档为裁量“可以并处”而严重档为羁束“处”。"
    (fun f =>
      ⟨f.individualAgentViolatedLaw,
       fsAnd3 f.individualAgentViolatedLaw f.seriousCircumstances.not
         (optNatLeStatus f.imposedFineFen (some 2000000)),
       fsAnd3 f.individualAgentViolatedLaw f.seriousCircumstances
         (optNatInRangeStatus f.imposedFineFen 2000000 10000000)⟩)
    (externalFacts := ["是否个人保险代理人违法、是否情节严重及拟处罚款（分）"])

theorem art172_individual_agent_penalty_full_spec (f : Art172Facts) :
    ((art172IndividualAgentPenalty.expected f).warningTriggered = .established ↔
      f.individualAgentViolatedLaw = .established) ∧
    ((art172IndividualAgentPenalty.expected f).warningTriggered = .negated ↔
      f.individualAgentViolatedLaw = .negated) ∧
    ((art172IndividualAgentPenalty.expected f).ordinaryFineWithin0To20k = .established ↔
      f.individualAgentViolatedLaw = .established ∧
      f.seriousCircumstances = .negated ∧
      ∃ fine, f.imposedFineFen = some fine ∧ fine ≤ 2000000) ∧
    ((art172IndividualAgentPenalty.expected f).ordinaryFineWithin0To20k = .negated ↔
      f.individualAgentViolatedLaw = .negated ∨
      f.seriousCircumstances = .established ∨
      ∃ fine, f.imposedFineFen = some fine ∧ 2000000 < fine) ∧
    ((art172IndividualAgentPenalty.expected f).seriousFineWithin20kTo100k = .established ↔
      f.individualAgentViolatedLaw = .established ∧
      f.seriousCircumstances = .established ∧
      ∃ fine, f.imposedFineFen = some fine ∧ 2000000 ≤ fine ∧ fine ≤ 10000000) ∧
    ((art172IndividualAgentPenalty.expected f).seriousFineWithin20kTo100k = .negated ↔
      f.individualAgentViolatedLaw = .negated ∨
      f.seriousCircumstances = .negated ∨
      ∃ fine, f.imposedFineFen = some fine ∧ ¬ (2000000 ≤ fine ∧ fine ≤ 10000000)) := by
  simp [art172IndividualAgentPenalty, LegalModel.literal, fsAnd3_est, fsAnd3_neg,
    fs_not_eq_established_iff, fs_not_eq_negated_iff, optNatLeStatus_est, optNatLeStatus_neg,
    optNatInRangeStatus_est, optNatInRangeStatus_neg]

/-- 第172条精确2万元（`2_000_000`分）端点重叠与分流见证。 -/
theorem art172_boundary_overlap_witness :
    let ordinaryAt20k : Art172Facts := ⟨.established, .negated, some 2000000⟩
    let seriousAt20k : Art172Facts := ⟨.established, .established, some 2000000⟩
    let seriousBelow20k : Art172Facts := ⟨.established, .established, some 1999999⟩
    (art172IndividualAgentPenalty.expected ordinaryAt20k).ordinaryFineWithin0To20k = .established ∧
    (art172IndividualAgentPenalty.expected seriousAt20k).seriousFineWithin20kTo100k = .established ∧
    (art172IndividualAgentPenalty.expected seriousBelow20k).seriousFineWithin20kTo100k = .negated := by
  decide

/-- 第173条：外国保险机构擅设代表机构（5万–30万元）与代表机构违规从事经营（20万元分界1–5倍/20万–100万及撤换首席代表/撤销机构）。 -/
@[legal_model] structure Art173Facts where
  unauthorizedForeignRepOffice : FactStatus
  repOfficeEngagedInBusiness : FactStatus
  hasIllegalGain : FactStatus
  illegalGainFen : Option Nat
  imposedFineFen : Option Nat
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art173Outcome where
  unauthorizedSetupFineWithin50kTo300k : FactStatus
  illegalOpsFineWithinStatutoryRange : FactStatus
  repOfficeRevocationTriggered : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art173ForeignRepOfficePenalty : LegalModel (Art173Facts → Art173Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 173) "2"
      "外国保险机构在中华人民共和国境内设立的代表机构从事保险经营活动的，由保险监督管理机构责令改正，没收违法所得，并处违法所得一倍以上五倍以下的罚款；没有违法所得或者违法所得不足二十万元的，处二十万元以上一百万元以下的罚款；对其首席代表可以责令撤换；情节严重的，撤销其代表机构。")
    "擅自设立外国代表机构的由国务院保险监管机构取缔并处5万至30万元罚款；代表机构从事经营活动的责令改正、没收违法所得、按20万元分界处1–5倍或20万–100万元罚款并可责令撤换首席代表，情节严重撤销代表机构。"
    "注意第1款取缔权专属国务院保险监督管理机构，第2款处罚权归保险监督管理机构。"
    (fun f =>
      let p1Fine :=
        f.unauthorizedForeignRepOffice.and (optNatInRangeStatus f.imposedFineFen 5000000 30000000)
      let p2Range : FactStatus :=
        match f.hasIllegalGain, f.illegalGainFen, f.imposedFineFen with
        | .negated, _, some fine =>
          FactStatus.ofBool (decide (20000000 ≤ fine ∧ fine ≤ 100000000))
        | .established, some g, some fine =>
          if g < 20000000 then
            FactStatus.ofBool (decide (20000000 ≤ fine ∧ fine ≤ 100000000))
          else
            FactStatus.ofBool (decide (g ≤ fine ∧ fine ≤ 5 * g))
        | _, _, _ => .undetermined
      ⟨p1Fine,
       f.repOfficeEngagedInBusiness.and p2Range,
       f.repOfficeEngagedInBusiness.and f.seriousCircumstances⟩)
    (supporting := [.related
      (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 173) "1"
        "外国保险机构未经国务院保险监督管理机构批准，擅自在中华人民共和国境内设立代表机构的，由国务院保险监督管理机构予以取缔，处五万元以上三十万元以下的罚款。")
      "第173条第1款擅自设立代表机构取缔与罚款"])
    (externalFacts := ["是否擅设代表机构、代表机构是否违规经营、违法所得与罚款（分）及是否情节严重"])

theorem art173_foreign_rep_penalty_full_spec (f : Art173Facts) :
    ((art173ForeignRepOfficePenalty.expected f).unauthorizedSetupFineWithin50kTo300k = .established ↔
      f.unauthorizedForeignRepOffice = .established ∧
      ∃ fine, f.imposedFineFen = some fine ∧ 5000000 ≤ fine ∧ fine ≤ 30000000) ∧
    ((art173ForeignRepOfficePenalty.expected f).unauthorizedSetupFineWithin50kTo300k = .negated ↔
      f.unauthorizedForeignRepOffice = .negated ∨
      ∃ fine, f.imposedFineFen = some fine ∧ ¬ (5000000 ≤ fine ∧ fine ≤ 30000000)) ∧
    ((art173ForeignRepOfficePenalty.expected f).illegalOpsFineWithinStatutoryRange = .established ↔
      f.repOfficeEngagedInBusiness = .established ∧
      ((f.hasIllegalGain = .negated ∧
        ∃ fine, f.imposedFineFen = some fine ∧ 20000000 ≤ fine ∧ fine ≤ 100000000) ∨
       (f.hasIllegalGain = .established ∧
        ∃ g fine, f.illegalGainFen = some g ∧ f.imposedFineFen = some fine ∧
          ((g < 20000000 ∧ 20000000 ≤ fine ∧ fine ≤ 100000000) ∨
           (20000000 ≤ g ∧ g ≤ fine ∧ fine ≤ 5 * g))))) ∧
    ((art173ForeignRepOfficePenalty.expected f).illegalOpsFineWithinStatutoryRange = .negated ↔
      f.repOfficeEngagedInBusiness = .negated ∨
      ((f.hasIllegalGain = .negated ∧
        ∃ fine, f.imposedFineFen = some fine ∧ ¬ (20000000 ≤ fine ∧ fine ≤ 100000000)) ∨
       (f.hasIllegalGain = .established ∧
        ∃ g fine, f.illegalGainFen = some g ∧ f.imposedFineFen = some fine ∧
          ((g < 20000000 ∧ ¬ (20000000 ≤ fine ∧ fine ≤ 100000000)) ∨
           (20000000 ≤ g ∧ ¬ (g ≤ fine ∧ fine ≤ 5 * g)))))) ∧
    ((art173ForeignRepOfficePenalty.expected f).repOfficeRevocationTriggered = .established ↔
      f.repOfficeEngagedInBusiness = .established ∧ f.seriousCircumstances = .established) ∧
    ((art173ForeignRepOfficePenalty.expected f).repOfficeRevocationTriggered = .negated ↔
      f.repOfficeEngagedInBusiness = .negated ∨ f.seriousCircumstances = .negated) := by
  cases hg : f.hasIllegalGain <;> cases hgv : f.illegalGainFen <;> cases hf : f.imposedFineFen <;>
    simp [art173ForeignRepOfficePenalty, LegalModel.literal, hg, hgv, hf,
      fs_and_eq_established_iff, fs_and_eq_negated_iff, optNatInRangeStatus_est,
      optNatInRangeStatus_neg]
  · case established.some.some g fine =>
    by_cases hlt : g < 20000000
    · have hge : ¬ 20000000 ≤ g := by omega
      by_cases h1 : 20000000 ≤ fine <;> by_cases h2 : fine ≤ 100000000 <;>
        simp [hlt, hge, FactStatus.ofBool, h1, h2]
      · omega
      · omega
    · have hge : 20000000 ≤ g := by omega
      by_cases h1 : g ≤ fine <;> by_cases h2 : fine ≤ 5 * g <;>
        simp [hlt, hge, FactStatus.ofBool, h1, h2]
      · omega
      · omega
  · case negated.none.some fine =>
    by_cases h1 : 20000000 ≤ fine <;> by_cases h2 : fine ≤ 100000000 <;>
      simp [FactStatus.ofBool, h1, h2]
    · omega
    · omega
  · case negated.some.some g fine =>
    by_cases h1 : 20000000 ≤ fine <;> by_cases h2 : fine ≤ 100000000 <;>
      simp [FactStatus.ofBool, h1, h2]
    · omega
    · omega

/-- 第174条：尚不构成犯罪的保险诈骗三情形与鉴定评估证明人故意出具虚假证明协助处罚。 -/
@[legal_model] structure Art174Facts where
  fabricatedSubjectMatterForClaim : FactStatus
  fabricatedAccidentCauseOrExaggeratedLoss : FactStatus
  intentionallyCausedAccidentForClaim : FactStatus
  appraiserOrWitnessIntentionallyProvidedFalseProof : FactStatus
  constitutesCrime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art174InsuranceFraudAdminPenalty : LegalModel (Art174Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 174) "1"
      "投保人、被保险人或者受益人有下列行为之一，进行保险诈骗活动，尚不构成犯罪的，依法给予行政处罚：\n（一）投保人故意虚构保险标的，骗取保险金的；\n（二）编造未曾发生的保险事故，或者编造虚假的事故原因或者夸大损失程度，骗取保险金的；\n（三）故意造成保险事故，骗取保险金的。")
    "投保人、被保险人、受益人实施三类保险诈骗行为之一，或鉴定人、评估人、证明人故意提供虚假证明文件为保险诈骗提供条件，且尚不构成犯罪的，依法给予行政处罚。"
    "构成犯罪的移送司法机关依刑法第198条及本法第179条追究刑事责任。"
    (fun f =>
      (fsOr4 f.fabricatedSubjectMatterForClaim f.fabricatedAccidentCauseOrExaggeratedLoss
        f.intentionallyCausedAccidentForClaim f.appraiserOrWitnessIntentionallyProvidedFalseProof).and
        f.constitutesCrime.not)
    (supporting := [.related
      (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 174) "2"
        "保险事故的鉴定人、评估人、证明人故意提供虚假的证明文件，为投保人、被保险人或者受益人进行保险诈骗提供条件的，依照前款规定给予处罚。")
      "第174条第2款鉴定评估证明人故意提供虚假证明协助处罚"])
    (externalFacts := ["三类保险诈骗或故意提供虚假证明行为以及是否尚不构成犯罪"])

theorem art174_insurance_fraud_admin_full_spec (f : Art174Facts) :
    (art174InsuranceFraudAdminPenalty.expected f = .established ↔
      (f.fabricatedSubjectMatterForClaim = .established ∨
       f.fabricatedAccidentCauseOrExaggeratedLoss = .established ∨
       f.intentionallyCausedAccidentForClaim = .established ∨
       f.appraiserOrWitnessIntentionallyProvidedFalseProof = .established) ∧
      f.constitutesCrime = .negated) ∧
    (art174InsuranceFraudAdminPenalty.expected f = .negated ↔
      (f.fabricatedSubjectMatterForClaim = .negated ∧
       f.fabricatedAccidentCauseOrExaggeratedLoss = .negated ∧
       f.intentionallyCausedAccidentForClaim = .negated ∧
       f.appraiserOrWitnessIntentionallyProvidedFalseProof = .negated) ∨
      f.constitutesCrime = .established) := by
  simp [art174InsuranceFraudAdminPenalty, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fsOr4_est, fsOr4_neg, fs_not_eq_established_iff,
    fs_not_eq_negated_iff]

/-- 第175条：违反本法规定给他人造成损害的，依法承担民事责任。 -/
@[legal_model] structure Art175Facts where
  violatedInsuranceLaw : FactStatus
  causedDamageToOthers : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art175CivilLiability : LegalModel (Art175Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 175) "1"
      "违反本法规定，给他人造成损害的，依法承担民事责任。")
    "违反本法规定并给他人造成损害的，依法承担民事责任。"
    "具体归责原则、因果关系与损害赔偿数额衔接民法典。"
    (fun f => f.violatedInsuranceLaw.and f.causedDamageToOthers)
    (externalFacts := ["是否违反本法及是否给他人造成损害"])

theorem art175_civil_liability_full_spec (f : Art175Facts) :
    (art175CivilLiability.expected f = .established ↔
      f.violatedInsuranceLaw = .established ∧ f.causedDamageToOthers = .established) ∧
    (art175CivilLiability.expected f = .negated ↔
      f.violatedInsuranceLaw = .negated ∨ f.causedDamageToOthers = .negated) := by
  simp [art175CivilLiability, LegalModel.literal, fs_and_eq_established_iff, fs_and_eq_negated_iff]

/-- 第176条：拒绝、阻碍依法监督检查调查且未使用暴力、威胁方法的，依法给予治安管理处罚。 -/
@[legal_model] structure Art176Facts where
  refusedOrObstructedLawfulInspection : FactStatus
  usedViolenceOrThreats : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art176PublicSecurityPenalty : LegalModel (Art176Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 176) "1"
      "拒绝、阻碍保险监督管理机构及其工作人员依法行使监督检查、调查职权，未使用暴力、威胁方法的，依法给予治安管理处罚。")
    "拒绝或阻碍监管机构及其工作人员依法行使检查调查职权且未使用暴力、威胁方法的，给予治安管理处罚。"
    "使用暴力、威胁方法构成妨害公务罪的，衔接第179条及刑法处理。"
    (fun f => f.refusedOrObstructedLawfulInspection.and f.usedViolenceOrThreats.not)
    (externalFacts := ["是否拒绝阻碍依法检查调查及是否使用暴力或威胁方法"])

theorem art176_public_security_penalty_full_spec (f : Art176Facts) :
    (art176PublicSecurityPenalty.expected f = .established ↔
      f.refusedOrObstructedLawfulInspection = .established ∧ f.usedViolenceOrThreats = .negated) ∧
    (art176PublicSecurityPenalty.expected f = .negated ↔
      f.refusedOrObstructedLawfulInspection = .negated ∨ f.usedViolenceOrThreats = .established) := by
  simp [art176PublicSecurityPenalty, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 第177条：违反法律、行政法规且情节严重的，国务院保险监管机构可禁止责任人员一定期限直至终身进入保险业。 -/
@[legal_model] structure Art177Facts where
  violatedLawsOrAdminRegs : FactStatus
  seriousCircumstances : FactStatus
  decidedByStateCouncilRegulator : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art177IndustryEntryBan : LegalModel (Art177Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 177) "1"
      "违反法律、行政法规的规定，情节严重的，国务院保险监督管理机构可以禁止有关责任人员一定期限直至终身进入保险业。")
    "违反法律、行政法规且情节严重的，国务院保险监管机构有权对有关责任人员作出一定期限直至终身行业禁入决定。"
    "行业禁入决定权专属国务院保险监督管理机构。"
    (fun f => fsAnd3 f.violatedLawsOrAdminRegs f.seriousCircumstances f.decidedByStateCouncilRegulator)
    (externalFacts := ["是否违反法律行政法规、是否情节严重及是否由国务院保险监管机构作出决定"])

theorem art177_industry_entry_ban_full_spec (f : Art177Facts) :
    (art177IndustryEntryBan.expected f = .established ↔
      f.violatedLawsOrAdminRegs = .established ∧
      f.seriousCircumstances = .established ∧
      f.decidedByStateCouncilRegulator = .established) ∧
    (art177IndustryEntryBan.expected f = .negated ↔
      f.violatedLawsOrAdminRegs = .negated ∨
      f.seriousCircumstances = .negated ∨
      f.decidedByStateCouncilRegulator = .negated) := by
  simp [art177IndustryEntryBan, LegalModel.literal, fsAnd3_est, fsAnd3_neg]

/-- 第178条明列的保险监管机构工作人员七项失职处分事由。 -/
@[legal_model, legal_non_action] inductive Art178OfficialMisconduct where
  | unlawfulEntityApproval
  | unlawfulClauseRateApproval
  | unlawfulOnsiteInspection
  | unlawfulAccountQueryOrFreeze
  | tradeSecretDisclosure
  | unlawfulAdminPenalty
  | otherAbuseOrNeglect
  deriving DecidableEq, Repr

@[legal_model] def art178Misconducts : LegalModel (List Art178OfficialMisconduct) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 178) "1"
      "保险监督管理机构从事监督管理工作的人员有下列情形之一的，依法给予处分：\n（一）违反规定批准机构的设立的；\n（二）违反规定进行保险条款、保险费率审批的；\n（三）违反规定进行现场检查的；\n（四）违反规定查询账户或者冻结资金的；\n（五）泄露其知悉的有关单位和个人的商业秘密的；\n（六）违反规定实施行政处罚的；\n（七）滥用职权、玩忽职守的其他行为。")
    "第178条完整明列保险监管工作人员依法应予处分的七项违法失职情形。"
    "构成犯罪的同步衔接第179条追究刑事责任。"
    [.unlawfulEntityApproval, .unlawfulClauseRateApproval, .unlawfulOnsiteInspection,
     .unlawfulAccountQueryOrFreeze, .tradeSecretDisclosure, .unlawfulAdminPenalty,
     .otherAbuseOrNeglect]

@[legal_model] def art178MisconductsMap : EnumerationMapping art178Misconducts :=
  art178Misconducts.mapAtoms
    [("违反规定批准机构的设立的", .unlawfulEntityApproval),
     ("违反规定进行保险条款、保险费率审批的", .unlawfulClauseRateApproval),
     ("违反规定进行现场检查的", .unlawfulOnsiteInspection),
     ("违反规定查询账户或者冻结资金的", .unlawfulAccountQueryOrFreeze),
     ("泄露其知悉的有关单位和个人的商业秘密的", .tradeSecretDisclosure),
     ("违反规定实施行政处罚的", .unlawfulAdminPenalty),
     ("滥用职权、玩忽职守的其他行为", .otherAbuseOrNeglect)]

@[legal_model] structure Art178Facts where
  isRegulatorSupervisionStaff : FactStatus
  unlawfulApprovalOrInspectionOrFreeze : FactStatus
  secretLeakUnlawfulPenaltyOrOtherAbuse : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art178OfficialDisciplinarySanction : LegalModel (Art178Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 178) "1"
      "保险监督管理机构从事监督管理工作的人员有下列情形之一的，依法给予处分：\n（一）违反规定批准机构的设立的；\n（二）违反规定进行保险条款、保险费率审批的；\n（三）违反规定进行现场检查的；\n（四）违反规定查询账户或者冻结资金的；\n（五）泄露其知悉的有关单位和个人的商业秘密的；\n（六）违反规定实施行政处罚的；\n（七）滥用职权、玩忽职守的其他行为。")
    "监管机构工作人员实施七项违法失职情形之一的，依法给予处分。"
    "处分种类依公务员法及公职人员政务处分法确定。"
    (fun f =>
      f.isRegulatorSupervisionStaff.and
        (f.unlawfulApprovalOrInspectionOrFreeze.or f.secretLeakUnlawfulPenaltyOrOtherAbuse))
    (externalFacts := ["是否监管工作人员及是否实施七项失职情形之一"])

theorem art178_official_disciplinary_full_spec (f : Art178Facts) :
    (art178OfficialDisciplinarySanction.expected f = .established ↔
      f.isRegulatorSupervisionStaff = .established ∧
      (f.unlawfulApprovalOrInspectionOrFreeze = .established ∨
       f.secretLeakUnlawfulPenaltyOrOtherAbuse = .established)) ∧
    (art178OfficialDisciplinarySanction.expected f = .negated ↔
      f.isRegulatorSupervisionStaff = .negated ∨
      (f.unlawfulApprovalOrInspectionOrFreeze = .negated ∧
       f.secretLeakUnlawfulPenaltyOrOtherAbuse = .negated)) := by
  simp [art178OfficialDisciplinarySanction, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_or_eq_established_iff, fs_or_eq_negated_iff]

/-- 第179条：违反本法规定构成犯罪的，依法追究刑事责任。 -/
@[legal_model] structure Art179Facts where
  violatedInsuranceLaw : FactStatus
  constitutesCrimeUnderCriminalLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art179CriminalLiability : LegalModel (Art179Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 179) "1"
      "违反本法规定，构成犯罪的，依法追究刑事责任。")
    "违反本法规定并达到刑法追诉标准构成犯罪的，依法追究刑事责任。"
    "具体罪名及量刑由《刑法》保险诈骗罪、非法经营罪、擅自设立金融机构罪等确定。"
    (fun f => f.violatedInsuranceLaw.and f.constitutesCrimeUnderCriminalLaw)
    (externalFacts := ["是否违反本法及是否构成刑法犯罪"])

theorem art179_criminal_liability_full_spec (f : Art179Facts) :
    (art179CriminalLiability.expected f = .established ↔
      f.violatedInsuranceLaw = .established ∧ f.constitutesCrimeUnderCriminalLaw = .established) ∧
    (art179CriminalLiability.expected f = .negated ↔
      f.violatedInsuranceLaw = .negated ∨ f.constitutesCrimeUnderCriminalLaw = .negated) := by
  simp [art179CriminalLiability, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff]

/-! ## 第八章 附则（第180至185条） -/

/-- 第180条：保险行业协会——保险公司强制入会，代理人/经纪人/公估机构自愿入会（社会团体法人）。 -/
@[legal_model] structure Art180Facts where
  isInsuranceCompany : FactStatus
  isAgentBrokerOrAdjuster : FactStatus
  joinedInsuranceAssociation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art180Outcome where
  mandatoryMembershipCompliant : FactStatus
  optionalMembershipPermitted : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art180IndustryAssociationMembership : LegalModel (Art180Facts → Art180Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 180) "1"
      "保险公司应当加入保险行业协会。保险代理人、保险经纪人、保险公估机构可以加入保险行业协会。")
    "保险公司负有强制加入保险行业协会义务，保险代理人、经纪人、公估机构享有自愿加入权；保险行业协会为保险业自律性社会团体法人。"
    "两类主体在入会义务上的强制与任意不对称直接源自法条“应当”与“可以”之区分。"
    (fun f =>
      ⟨f.isInsuranceCompany.not.or f.joinedInsuranceAssociation,
       f.isAgentBrokerOrAdjuster⟩)
    (supporting := [.related
      (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 180) "2"
        "保险行业协会是保险业的自律性组织，是社会团体法人。")
      "第180条第2款自律性社会团体法人定位"])
    (externalFacts := ["主体是否保险公司或中介公估机构以及是否加入保险行业协会"])

theorem art180_association_membership_full_spec (f : Art180Facts) :
    ((art180IndustryAssociationMembership.expected f).mandatoryMembershipCompliant = .established ↔
      f.isInsuranceCompany = .negated ∨ f.joinedInsuranceAssociation = .established) ∧
    ((art180IndustryAssociationMembership.expected f).mandatoryMembershipCompliant = .negated ↔
      f.isInsuranceCompany = .established ∧ f.joinedInsuranceAssociation = .negated) ∧
    ((art180IndustryAssociationMembership.expected f).optionalMembershipPermitted = .established ↔
      f.isAgentBrokerOrAdjuster = .established) ∧
    ((art180IndustryAssociationMembership.expected f).optionalMembershipPermitted = .negated ↔
      f.isAgentBrokerOrAdjuster = .negated) := by
  simp [art180IndustryAssociationMembership, LegalModel.literal, fs_or_eq_established_iff,
    fs_or_eq_negated_iff, fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 第181条：保险公司以外的其他依法设立的保险组织经营的商业保险业务适用本法。 -/
@[legal_model] structure Art181Facts where
  isOtherLawfullyEstablishedInsuranceOrg : FactStatus
  operatesCommercialInsuranceBusiness : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art181OtherInsuranceOrgsApplicability : LegalModel (Art181Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 181) "1"
      "保险公司以外的其他依法设立的保险组织经营的商业保险业务，适用本法。")
    "保险公司以外的其他依法设立的保险组织（如相互保险组织等）经营商业保险业务的，适用本法。"
    "非商业性社会保险不因本条纳入本法。"
    (fun f => f.isOtherLawfullyEstablishedInsuranceOrg.and f.operatesCommercialInsuranceBusiness)
    (externalFacts := ["是否依法设立的其他保险组织及是否经营商业保险业务"])

theorem art181_other_orgs_full_spec (f : Art181Facts) :
    (art181OtherInsuranceOrgsApplicability.expected f = .established ↔
      f.isOtherLawfullyEstablishedInsuranceOrg = .established ∧
      f.operatesCommercialInsuranceBusiness = .established) ∧
    (art181OtherInsuranceOrgsApplicability.expected f = .negated ↔
      f.isOtherLawfullyEstablishedInsuranceOrg = .negated ∨
      f.operatesCommercialInsuranceBusiness = .negated) := by
  simp [art181OtherInsuranceOrgsApplicability, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff]

/-- 第182条：海上保险优先适用《海商法》，《海商法》未规定的补充适用本法。 -/
@[legal_model] structure Art182Facts where
  isMarineInsurance : FactStatus
  maritimeLawProvidesRule : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art182Outcome where
  maritimeLawGoverns : FactStatus
  insuranceLawFallbackApplies : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art182MarineInsuranceLexSpecialis : LegalModel (Art182Facts → Art182Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 182) "1"
      "海上保险适用《中华人民共和国海商法》的有关规定；《中华人民共和国海商法》未规定的，适用本法的有关规定。")
    "海上保险中，《海商法》有规定的优先适用《海商法》，《海商法》未规定的补充适用《保险法》。"
    "两项输出严格互斥互补，且在海商法有无规定未核定时保持未定。"
    (fun f =>
      ⟨f.isMarineInsurance.and f.maritimeLawProvidesRule,
       f.isMarineInsurance.and f.maritimeLawProvidesRule.not⟩)
    (externalFacts := ["是否属海上保险及《海商法》对争议事项是否有规定"])

theorem art182_marine_insurance_full_spec (f : Art182Facts) :
    ((art182MarineInsuranceLexSpecialis.expected f).maritimeLawGoverns = .established ↔
      f.isMarineInsurance = .established ∧ f.maritimeLawProvidesRule = .established) ∧
    ((art182MarineInsuranceLexSpecialis.expected f).maritimeLawGoverns = .negated ↔
      f.isMarineInsurance = .negated ∨ f.maritimeLawProvidesRule = .negated) ∧
    ((art182MarineInsuranceLexSpecialis.expected f).insuranceLawFallbackApplies = .established ↔
      f.isMarineInsurance = .established ∧ f.maritimeLawProvidesRule = .negated) ∧
    ((art182MarineInsuranceLexSpecialis.expected f).insuranceLawFallbackApplies = .negated ↔
      f.isMarineInsurance = .negated ∨ f.maritimeLawProvidesRule = .established) := by
  simp [art182MarineInsuranceLexSpecialis, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 第183条：外资保险公司与外国保险公司分公司适用本法，法律、行政法规另有规定的适用其规定。 -/
@[legal_model] structure Art183Facts where
  isForeignInvestedInsurerOrBranch : FactStatus
  specialLawOrAdminRegProvidesOtherwise : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art183Outcome where
  specialRuleGoverns : FactStatus
  insuranceLawDefaultApplies : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art183ForeignInsurerApplicability : LegalModel (Art183Facts → Art183Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 183) "1"
      "中外合资保险公司、外资独资保险公司、外国保险公司分公司适用本法规定；法律、行政法规另有规定的，适用其规定。")
    "中外合资、外资独资保险公司及外国保险公司分公司原则适用本法；法律、行政法规（如《外资保险公司管理条例》）另有规定的优先适用特别规定。"
    "两项规则路径在特别法有无另行规定明确时严格互斥。"
    (fun f =>
      ⟨f.isForeignInvestedInsurerOrBranch.and f.specialLawOrAdminRegProvidesOtherwise,
       f.isForeignInvestedInsurerOrBranch.and f.specialLawOrAdminRegProvidesOtherwise.not⟩)
    (externalFacts := ["是否三类外资保险主体及法律、行政法规是否另有特别规定"])

theorem art183_foreign_insurer_full_spec (f : Art183Facts) :
    ((art183ForeignInsurerApplicability.expected f).specialRuleGoverns = .established ↔
      f.isForeignInvestedInsurerOrBranch = .established ∧
      f.specialLawOrAdminRegProvidesOtherwise = .established) ∧
    ((art183ForeignInsurerApplicability.expected f).specialRuleGoverns = .negated ↔
      f.isForeignInvestedInsurerOrBranch = .negated ∨
      f.specialLawOrAdminRegProvidesOtherwise = .negated) ∧
    ((art183ForeignInsurerApplicability.expected f).insuranceLawDefaultApplies = .established ↔
      f.isForeignInvestedInsurerOrBranch = .established ∧
      f.specialLawOrAdminRegProvidesOtherwise = .negated) ∧
    ((art183ForeignInsurerApplicability.expected f).insuranceLawDefaultApplies = .negated ↔
      f.isForeignInvestedInsurerOrBranch = .negated ∨
      f.specialLawOrAdminRegProvidesOtherwise = .established) := by
  simp [art183ForeignInsurerApplicability, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 第184条：农业保险由法律、行政法规另行规定；强制保险有特别规定时优先适用特别规定。 -/
@[legal_model] structure Art184Facts where
  isAgriculturalInsurance : FactStatus
  isCompulsoryInsurance : FactStatus
  specialLawOrAdminRegForCompulsory : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art184Outcome where
  separateAgriculturalRulesApply : FactStatus
  specialCompulsoryRulesPreempt : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art184AgriculturalAndCompulsoryInsurance : LegalModel (Art184Facts → Art184Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 184) "1"
      "国家支持发展为农业生产服务的保险事业。农业保险由法律、行政法规另行规定。")
    "农业保险由法律、行政法规（如《农业保险条例》）另行规定；强制保险在法律、行政法规另有规定时优先适用该特别规定。"
    "强制保险特别法未作规定的事项仍补充适用本法一般规定。"
    (fun f =>
      ⟨f.isAgriculturalInsurance,
       f.isCompulsoryInsurance.and f.specialLawOrAdminRegForCompulsory⟩)
    (supporting := [.related
      (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 184) "2"
        "强制保险，法律、行政法规另有规定的，适用其规定。")
      "第184条第2款强制保险特别法优先"])
    (externalFacts := ["是否农业保险、是否强制保险及强制保险法律行政法规是否另有规定"])

theorem art184_agricultural_compulsory_full_spec (f : Art184Facts) :
    ((art184AgriculturalAndCompulsoryInsurance.expected f).separateAgriculturalRulesApply = .established ↔
      f.isAgriculturalInsurance = .established) ∧
    ((art184AgriculturalAndCompulsoryInsurance.expected f).separateAgriculturalRulesApply = .negated ↔
      f.isAgriculturalInsurance = .negated) ∧
    ((art184AgriculturalAndCompulsoryInsurance.expected f).specialCompulsoryRulesPreempt = .established ↔
      f.isCompulsoryInsurance = .established ∧ f.specialLawOrAdminRegForCompulsory = .established) ∧
    ((art184AgriculturalAndCompulsoryInsurance.expected f).specialCompulsoryRulesPreempt = .negated ↔
      f.isCompulsoryInsurance = .negated ∨ f.specialLawOrAdminRegForCompulsory = .negated) := by
  simp [art184AgriculturalAndCompulsoryInsurance, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff]

/-- 第185条：2009年修订本法自2009年10月1日起施行（2015年修正版文本留存原施行日期）。 -/
@[legal_model] structure Art185Facts where
  checkDate : Ymd
  deriving DecidableEq, Repr

@[legal_model] def art185HistoricalCommencementDate : LegalModel (Art185Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 185) "1"
      "本法自2009年10月1日起施行。")
    "判定核查公历日是否已达本条所载施行日2009年10月1日（含当日）；非法公历日期失败关闭返回未定。"
    "2015年4月24日第三次修正版文本留存2009年修订之原施行日，不据此推定2015年修正条文之溯及切换（no version cutover inferred）。"
    (fun f => ymdLeStatus ⟨2009, 10, 1⟩ f.checkDate)
    (externalFacts := ["待核查之有效公历日期"])

theorem art185_commencement_date_full_spec (f : Art185Facts) :
    (art185HistoricalCommencementDate.expected f = .established ↔
      f.checkDate.valid = true ∧ (⟨2009, 10, 1⟩ : Ymd).toOrdinal ≤ f.checkDate.toOrdinal) ∧
    (art185HistoricalCommencementDate.expected f = .negated ↔
      f.checkDate.valid = true ∧ f.checkDate.toOrdinal < (⟨2009, 10, 1⟩ : Ymd).toOrdinal) := by
  have hv : (⟨2009, 10, 1⟩ : Ymd).valid = true := by decide
  simp [art185HistoricalCommencementDate, LegalModel.literal, ymdLeStatus_est, ymdLeStatus_neg, hv]

end CnLaw.Semantics.CivilCommercial.InsuranceLawDisjoint.LegalLiabilityPart2AndSupp
