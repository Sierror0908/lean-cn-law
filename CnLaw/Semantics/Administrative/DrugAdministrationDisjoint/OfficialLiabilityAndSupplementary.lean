import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Administrative.DrugAdministrationDisjoint.Common

/-!
# 《中华人民共和国药品管理法》第十一章后半部与第十二章附则（未认领条款：第 139 至 143、145 至 155 条）

- **正式法名**：《中华人民共和国药品管理法》（全国目录 `cn_04_007`）
- **版本与施行**：2019 年 8 月 26 日修订，2019 年 12 月 1 日施行（版本键 `2019-12-01`；
  原文逐字核对固定镜像 `lexifina/china-law@8cfb75cfc5/法律/药品管理法`）。
- **已建模条款**：第十一章后半部 12 条（第 139 至 143 条、第 145 至 151 条）与第十二章附则全部 4 条（第 152 至 155 条），共 16 条。
  第 144 条已由主干既有模块 `CnLaw.Semantics.Administrative.DrugAdministration.MarketAccess` 覆盖，本模块严格隔离不重复登记。
- **核心跨条不对称与精确边界证明**：
  1. `art141_commercial_and_official_bribery_full_spec` 与 `art141_art142_bribery_ban_asymmetry`：第 141 条第 1 款 30–300 万元罚款覆盖持有人/生产企业/经营企业、购销回扣中的医疗机构及向医疗机构人员行贿中的代理人，但情节严重双部门吊证仅限于持有人/生产企业/经营企业三类主体；第 2 款向国家工作人员行贿须同时满足三类主体且发生在药品研制、生产、经营活动中，不待“情节严重”即直接终身禁业，而企业商业受贿（第 142 条第 1 款）情节严重方触发五年禁业，医疗机构人员受贿（第 142 条第 2 款）情节严重吊销执业证书；
  2. `art148_art149_serious_discipline_asymmetry`：同为瞒报/谎报/缓报/漏报药品安全事件且“情节严重”，县级以上地方政府责任人员（第 148 条二阶处分）可选降级/撤职/开除，而药监部门责任人员（第 149 条三阶处分）须一律给予开除处分；
  3. `art151_goods_value_pricing_fallback`：货值金额优先按违法生产销售标价计算，无标价时精确回退同类药品市场价格；
  4. `art155_effective_date_exact_boundary`：2019-11-30 尚未施行与 2019-12-01 施行首日的精确公历边界。
-/

namespace CnLaw.Semantics.Administrative.DrugAdministrationDisjoint.OfficialLiabilityAndSupplementary

open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.LegalModel
open CnLaw.Semantics.Administrative.DrugAdministrationDisjoint

/-! ## 第 139 至 143 条：处罚管辖、违规聘用、商业贿赂与虚假信息治安处罚 -/

/-- 第 139 条：第 115 至 138 条行政处罚管辖及撤销/吊销许可证件专属原发证部门要件。 -/
@[legal_model] structure Art139Facts where
  penaltyAuthorityIsCountyOrAboveDrugAdminPerDuty : FactStatus
  involvesLicenseRevocationOrCancellation : FactStatus
  decidedByOriginalApprovingOrIssuingDept : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art139PenaltyJurisdiction : LegalModel (Art139Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 139) "1"
      "本法第一百一十五条至第一百三十八条规定的行政处罚，由县级以上人民政府药品监督管理部门按照职责分工决定；撤销许可、吊销许可证件的，由原批准、发证的部门决定。")
    "第115至138条行政处罚由县级以上药监部门按职责分工决定；但凡涉及撤销许可或吊销许可证件，专属由原批准、发证部门决定。"
    "商业贿赂30万至300万元罚款与营业执照吊销由市场监管部门决定（第141条），不归本条单轨。"
    (fun f =>
      let revOk := f.involvesLicenseRevocationOrCancellation.not.or
        f.decidedByOriginalApprovingOrIssuingDept
      f.penaltyAuthorityIsCountyOrAboveDrugAdminPerDuty.and revOk)
    (externalFacts := ["处罚机关是否为按职责分工的县级以上药监部门", "是否涉及撤销许可或吊销许可证件", "是否由原批准发证部门决定"])

theorem art139_revocation_requires_original_issuer (f : Art139Facts) :
    (art139PenaltyJurisdiction.expected f = .established ↔
      f.penaltyAuthorityIsCountyOrAboveDrugAdminPerDuty = .established ∧
      (f.involvesLicenseRevocationOrCancellation = .negated ∨
       f.decidedByOriginalApprovingOrIssuingDept = .established)) ∧
    (art139PenaltyJurisdiction.expected f = .negated ↔
      f.penaltyAuthorityIsCountyOrAboveDrugAdminPerDuty = .negated ∨
      (f.involvesLicenseRevocationOrCancellation = .established ∧
       f.decidedByOriginalApprovingOrIssuingDept = .negated)) := by
  simp [art139PenaltyJurisdiction, LegalModel.literal, fs_and_eq_established_iff, fs_or_eq_established_iff, fs_not_eq_established_iff, fs_and_eq_negated_iff, fs_or_eq_negated_iff, fs_not_eq_negated_iff]

/-- 第 140 条：违规聘用人员责令解聘及 5–20 万元罚款要件。 -/
@[legal_model] structure Art140Facts where
  hiredPersonnelInViolationOfThisLaw : FactStatus
  fineFen : Option Nat
  deriving DecidableEq, Repr

@[legal_model] structure Art140Outcome where
  orderDismissalTriggered : FactStatus
  fineInRange : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art140UnlawfulHiringPenalty : LegalModel (Art140Facts → Art140Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 140) "1"
      "药品上市许可持有人、药品生产企业、药品经营企业或者医疗机构违反本法规定聘用人员的，由药品监督管理部门或者卫生健康主管部门责令解聘，处五万元以上二十万元以下的罚款。")
    "持有人、生产企业、经营企业或医疗机构违反本法规定聘用人员（如禁业人员、第50条患传染病直接接触药品人员等）的，责令解聘并处5万至20万元罚款。"
    "5万元 = 5_000_000 分，20万元 = 20_000_000 分。"
    (fun f =>
      ⟨f.hiredPersonnelInViolationOfThisLaw,
       f.hiredPersonnelInViolationOfThisLaw.and (inFineRangeFen f.fineFen 5000000 20000000)⟩)
    (externalFacts := ["是否违反本法规定聘用人员", "罚款额（分）"])

theorem art140_hiring_fine_boundaries :
    (art140UnlawfulHiringPenalty.expected ⟨.established, some 5000000⟩).fineInRange = .established ∧
    (art140UnlawfulHiringPenalty.expected ⟨.established, some 4999999⟩).fineInRange = .negated ∧
    (art140UnlawfulHiringPenalty.expected ⟨.established, some 20000000⟩).fineInRange = .established ∧
    (art140UnlawfulHiringPenalty.expected ⟨.established, some 20000001⟩).fineInRange = .negated := by
  decide

/-- 第 141 条：商业贿赂 30–300 万元罚款、双部门吊销证照及向国家工作人员行贿终身禁业要件。
明确区分第 1 款罚款主体（持有人/生产企业/经营企业、购销回扣中的医疗机构、向医疗机构人员行贿中的代理人）、
第 1 款情节严重双吊证专属主体（仅持有人/生产企业/经营企业），以及第 2 款终身禁业主体与活动范围
（仅持有人/生产企业/经营企业在药品研制、生产、经营中向国家工作人员行贿）。 -/
@[legal_model] structure Art141Facts where
  /-- 违法主体是否具有药品上市许可持有人、药品生产企业或药品经营企业身份（三类可吊证且受第 2 款规制之主体）。 -/
  isMahManufacturerOrDistributor : FactStatus
  /-- 违法主体是否具有医疗机构身份（第 1 款购销回扣受罚款，但仅具医疗机构身份时不适用第 1 款双吊证与第 2 款终身禁业）。 -/
  isMedicalInstitution : FactStatus
  /-- 违法主体是否具有上述三类企业的代理人身份（第 1 款向使用其药品的医疗机构人员行贿受罚款，但仅具代理人身份时不适用第 1 款双吊证与第 2 款终身禁业）。 -/
  isEnterpriseAgent : FactStatus
  /-- 是否在药品购销中给予、收受回扣或者其他不正当利益（第 1 款前段）。 -/
  kickbackInDrugProcurementOrSales : FactStatus
  /-- 是否给予使用其药品的医疗机构的负责人、药品采购人员、医师、药师等有关人员财物或者其他不正当利益（第 1 款后段）。 -/
  bribedMedicalInstitutionStaff : FactStatus
  /-- 是否属于第 1 款“情节严重”。 -/
  circumstancesSerious : FactStatus
  /-- 市场监督管理部门拟处或已处罚款额（精确整数“分”）。 -/
  fineFen : Option Nat
  /-- 行贿行为是否发生在药品研制、生产、经营活动中（第 2 款活动范围要件）。 -/
  inDrugResearchMfgOrDistribution : FactStatus
  /-- 是否向国家工作人员行贿（第 2 款行为要件）。 -/
  bribedStateFunctionary : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art141Outcome where
  marketRegFineInRange : FactStatus
  seriousDualLicenseRevocationTriggered : FactStatus
  lifetimeIndustryBanTriggered : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art141CommercialAndOfficialBriberyPenalty : LegalModel (Art141Facts → Art141Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 141) "1"
      "药品上市许可持有人、药品生产企业、药品经营企业或者医疗机构在药品购销中给予、收受回扣或者其他不正当利益的，药品上市许可持有人、药品生产企业、药品经营企业或者代理人给予使用其药品的医疗机构的负责人、药品采购人员、医师、药师等有关人员财物或者其他不正当利益的，由市场监督管理部门没收违法所得，并处三十万元以上三百万元以下的罚款；情节严重的，吊销药品上市许可持有人、药品生产企业、药品经营企业营业执照，并由药品监督管理部门吊销药品批准证明文件、药品生产许可证、药品经营许可证。")
    "第1款区分两类罚款主体-行为轨道（三类药企/持有人或医疗机构购销回扣；三类药企/持有人或代理人向医疗机构有关人员给付财物或不正当利益）并处30万至300万元罚款，但情节严重时的营业执照与药品批准/生产/经营许可证双吊证仅适用于持有人、生产企业、经营企业三类主体；第2款终身禁止从事药品生产经营活动限于该三类主体在药品研制、生产、经营中向国家工作人员行贿，无需“情节严重”前置。"
    "对应第88条商业贿赂禁令；30万元 = 30_000_000 分，300万元 = 300_000_000 分。仅具医疗机构身份的单位在药品购销中收受回扣仍落入第1款罚款范围，但不得仅据本款判定双重吊证；非三类主体或在非药品研制/生产/经营活动中向国家工作人员行贿不得仅据第2款推出终身禁业。"
    (fun f =>
      let procurementKickbackViolation :=
        (f.isMahManufacturerOrDistributor.or f.isMedicalInstitution).and
          f.kickbackInDrugProcurementOrSales
      let medicalStaffBriberyViolation :=
        (f.isMahManufacturerOrDistributor.or f.isEnterpriseAgent).and
          f.bribedMedicalInstitutionStaff
      let para1FineSubjectViolation :=
        procurementKickbackViolation.or medicalStaffBriberyViolation
      let fineOk := para1FineSubjectViolation.and
        (inFineRangeFen f.fineFen 30000000 300000000)
      let serRev := f.isMahManufacturerOrDistributor.and
        ((f.kickbackInDrugProcurementOrSales.or f.bribedMedicalInstitutionStaff).and
          f.circumstancesSerious)
      let lifetimeBan := f.isMahManufacturerOrDistributor.and
        (f.inDrugResearchMfgOrDistribution.and f.bribedStateFunctionary)
      ⟨fineOk, serRev, lifetimeBan⟩)
    (supporting := [
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 141) "2"
        "药品上市许可持有人、药品生产企业、药品经营企业在药品研制、生产、经营中向国家工作人员行贿的，对法定代表人、主要负责人、直接负责的主管人员和其他责任人员终身禁止从事药品生产经营活动。")
        "第2款明确限于三类主体在药品研制、生产、经营中向国家工作人员行贿，直接触发责任人员终身禁业。"
    ])
    (externalFacts := [
      "主体是否属药品上市许可持有人/药品生产企业/药品经营企业",
      "主体是否属医疗机构",
      "主体是否属上述三类企业的代理人",
      "是否在药品购销中给予/收受回扣或其他不正当利益",
      "是否向使用其药品的医疗机构负责人/采购人员/医师/药师等有关人员给付财物或不正当利益",
      "是否情节严重",
      "罚款额（分）",
      "行贿行为是否发生在药品研制、生产、经营活动中",
      "是否向国家工作人员行贿"
    ])

/-- 第 141 条全称三态充要刻画定理：对任意输入分别证明第 1 款 30–300 万元罚款、
第 1 款限三类主体的情节严重双吊证，以及第 2 款限三类主体且限于药品研制/生产/经营活动之
向国家工作人员行贿终身禁业的成立与否定充要条件。 -/
theorem art141_commercial_and_official_bribery_full_spec (f : Art141Facts) :
    ((art141CommercialAndOfficialBriberyPenalty.expected f).marketRegFineInRange = .established ↔
      (((f.isMahManufacturerOrDistributor = .established ∨ f.isMedicalInstitution = .established) ∧
        f.kickbackInDrugProcurementOrSales = .established) ∨
       ((f.isMahManufacturerOrDistributor = .established ∨ f.isEnterpriseAgent = .established) ∧
        f.bribedMedicalInstitutionStaff = .established)) ∧
      (∃ v, f.fineFen = some v ∧ 30000000 ≤ v ∧ v ≤ 300000000)) ∧
    ((art141CommercialAndOfficialBriberyPenalty.expected f).marketRegFineInRange = .negated ↔
      ((((f.isMahManufacturerOrDistributor = .negated ∧ f.isMedicalInstitution = .negated) ∨
         f.kickbackInDrugProcurementOrSales = .negated) ∧
        ((f.isMahManufacturerOrDistributor = .negated ∧ f.isEnterpriseAgent = .negated) ∨
         f.bribedMedicalInstitutionStaff = .negated)) ∨
       (∃ v, f.fineFen = some v ∧ (v < 30000000 ∨ 300000000 < v)))) ∧
    ((art141CommercialAndOfficialBriberyPenalty.expected f).seriousDualLicenseRevocationTriggered = .established ↔
      f.isMahManufacturerOrDistributor = .established ∧
      (f.kickbackInDrugProcurementOrSales = .established ∨ f.bribedMedicalInstitutionStaff = .established) ∧
      f.circumstancesSerious = .established) ∧
    ((art141CommercialAndOfficialBriberyPenalty.expected f).seriousDualLicenseRevocationTriggered = .negated ↔
      f.isMahManufacturerOrDistributor = .negated ∨
      (f.kickbackInDrugProcurementOrSales = .negated ∧ f.bribedMedicalInstitutionStaff = .negated) ∨
      f.circumstancesSerious = .negated) ∧
    ((art141CommercialAndOfficialBriberyPenalty.expected f).lifetimeIndustryBanTriggered = .established ↔
      f.isMahManufacturerOrDistributor = .established ∧
      f.inDrugResearchMfgOrDistribution = .established ∧
      f.bribedStateFunctionary = .established) ∧
    ((art141CommercialAndOfficialBriberyPenalty.expected f).lifetimeIndustryBanTriggered = .negated ↔
      f.isMahManufacturerOrDistributor = .negated ∨
      f.inDrugResearchMfgOrDistribution = .negated ∨
      f.bribedStateFunctionary = .negated) := by
  have hfine := inFineRangeFen_spec f.fineFen 30000000 300000000 (by decide)
  simp [art141CommercialAndOfficialBriberyPenalty, LegalModel.literal,
    fs_and_eq_established_iff, fs_and_eq_negated_iff,
    fs_or_eq_established_iff, fs_or_eq_negated_iff, hfine.1, hfine.2]

/-- 第 142 条：企业人员与医疗机构人员收受商业贿赂分流责任（5 年禁业 vs. 吊销执业证书）要件。 -/
@[legal_model] structure Art142Facts where
  enterpriseStaffReceivedBribe : FactStatus
  medicalInstStaffReceivedBribe : FactStatus
  circumstancesSerious : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art142Outcome where
  enterpriseFiveYearIndustryBanTriggered : FactStatus
  medicalPracticeCertRevocationTriggered : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art142IndividualBribeTakingPenalty : LegalModel (Art142Facts → Art142Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 142) "1"
      "药品上市许可持有人、药品生产企业、药品经营企业的负责人、采购人员等有关人员在药品购销中收受其他药品上市许可持有人、药品生产企业、药品经营企业或者代理人给予的财物或者其他不正当利益的，没收违法所得，依法给予处罚；情节严重的，五年内禁止从事药品生产经营活动。")
    "企业人员收受其他药企或代理人贿赂情节严重的，五年内禁止从事药品生产经营活动；医疗机构人员收受药企或代理人贿赂情节严重的，还应当吊销其执业证书。"
    "与第141条第2款向国家工作人员行贿直接终身禁业形成清晰梯度区分。"
    (fun f =>
      ⟨f.enterpriseStaffReceivedBribe.and f.circumstancesSerious,
       f.medicalInstStaffReceivedBribe.and f.circumstancesSerious⟩)
    (supporting := [
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 142) "2"
        "医疗机构的负责人、药品采购人员、医师、药师等有关人员收受药品上市许可持有人、药品生产企业、药品经营企业或者代理人给予的财物或者其他不正当利益的，由卫生健康主管部门或者本单位给予处分，没收违法所得；情节严重的，还应当吊销其执业证书。")
        "第2款明确医疗机构人员受贿之行政处分、没收违法所得及情节严重吊销执业证书责任。"
    ])
    (externalFacts := ["企业人员是否收受贿赂", "医疗机构人员是否收受贿赂", "是否情节严重"])

theorem art142_bribe_taking_sanctions_iff (f : Art142Facts) :
    ((art142IndividualBribeTakingPenalty.expected f).enterpriseFiveYearIndustryBanTriggered = .established ↔
      f.enterpriseStaffReceivedBribe = .established ∧ f.circumstancesSerious = .established) ∧
    ((art142IndividualBribeTakingPenalty.expected f).enterpriseFiveYearIndustryBanTriggered = .negated ↔
      f.enterpriseStaffReceivedBribe = .negated ∨ f.circumstancesSerious = .negated) ∧
    ((art142IndividualBribeTakingPenalty.expected f).medicalPracticeCertRevocationTriggered = .established ↔
      f.medicalInstStaffReceivedBribe = .established ∧ f.circumstancesSerious = .established) ∧
    ((art142IndividualBribeTakingPenalty.expected f).medicalPracticeCertRevocationTriggered = .negated ↔
      f.medicalInstStaffReceivedBribe = .negated ∨ f.circumstancesSerious = .negated) := by
  simp [art142IndividualBribeTakingPenalty, LegalModel.literal,
    fs_and_eq_established_iff, fs_and_eq_negated_iff]

/-- 跨条不对称与主体/活动范围区分见证定理（第 141 条第 1、2 款 vs. 第 142 条）：
1. 经营企业在药品购销中收受回扣且情节严重、罚款 30 万元时，罚款合规且触发双重吊证（罚款少一分则否；情节严重改为否或待核时吊证相应为否或待核）；
2. 仅具医疗机构身份的单位在同等购销回扣、情节严重、罚款 30 万元情形下，罚款金额仍在法定范围内，但双重吊证不触发（仅具代理人身份向医疗机构人员行贿亦同）；
3. 经营企业在药品经营中向国家工作人员行贿即使“情节严重”为否亦直接触发终身禁业（而行贿状态为否/待核、主体仅为医疗机构或活动为非药品业务时均不触发第 2 款终身禁业），
   对照企业人员商业受贿非“情节严重”时不触发五年禁业（第 142 条第 1 款）及医疗机构人员商业受贿“情节严重”时吊销执业证书而非药品生产经营五年禁业（第 142 条第 2 款）。 -/
theorem art141_art142_bribery_ban_asymmetry :
    let distKickback : Art141Facts :=
      { isMahManufacturerOrDistributor := .established
        isMedicalInstitution := .negated
        isEnterpriseAgent := .negated
        kickbackInDrugProcurementOrSales := .established
        bribedMedicalInstitutionStaff := .negated
        circumstancesSerious := .established
        fineFen := some 30000000
        inDrugResearchMfgOrDistribution := .negated
        bribedStateFunctionary := .negated }
    let hospitalOnlyKickback : Art141Facts :=
      { distKickback with
        isMahManufacturerOrDistributor := .negated
        isMedicalInstitution := .established }
    let agentOnlyBribeStaff : Art141Facts :=
      { isMahManufacturerOrDistributor := .negated
        isMedicalInstitution := .negated
        isEnterpriseAgent := .established
        kickbackInDrugProcurementOrSales := .negated
        bribedMedicalInstitutionStaff := .established
        circumstancesSerious := .established
        fineFen := some 30000000
        inDrugResearchMfgOrDistribution := .negated
        bribedStateFunctionary := .negated }
    let distOfficialBribe : Art141Facts :=
      { isMahManufacturerOrDistributor := .established
        isMedicalInstitution := .negated
        isEnterpriseAgent := .negated
        kickbackInDrugProcurementOrSales := .negated
        bribedMedicalInstitutionStaff := .negated
        circumstancesSerious := .negated
        fineFen := none
        inDrugResearchMfgOrDistribution := .established
        bribedStateFunctionary := .established }
    let hospitalNonDrugOfficialBribe : Art141Facts :=
      { distOfficialBribe with
        isMahManufacturerOrDistributor := .negated
        isMedicalInstitution := .established
        inDrugResearchMfgOrDistribution := .negated }
    let distNonDrugOfficialBribe : Art141Facts :=
      { distOfficialBribe with
        inDrugResearchMfgOrDistribution := .negated }
    (art141CommercialAndOfficialBriberyPenalty.expected distKickback).marketRegFineInRange = .established ∧
    (art141CommercialAndOfficialBriberyPenalty.expected distKickback).seriousDualLicenseRevocationTriggered = .established ∧
    (art141CommercialAndOfficialBriberyPenalty.expected { distKickback with fineFen := some 29999999 }).marketRegFineInRange = .negated ∧
    (art141CommercialAndOfficialBriberyPenalty.expected { distKickback with circumstancesSerious := .negated }).seriousDualLicenseRevocationTriggered = .negated ∧
    (art141CommercialAndOfficialBriberyPenalty.expected { distKickback with circumstancesSerious := .undetermined }).seriousDualLicenseRevocationTriggered = .undetermined ∧
    (art141CommercialAndOfficialBriberyPenalty.expected hospitalOnlyKickback).marketRegFineInRange = .established ∧
    (art141CommercialAndOfficialBriberyPenalty.expected hospitalOnlyKickback).seriousDualLicenseRevocationTriggered = .negated ∧
    (art141CommercialAndOfficialBriberyPenalty.expected agentOnlyBribeStaff).marketRegFineInRange = .established ∧
    (art141CommercialAndOfficialBriberyPenalty.expected agentOnlyBribeStaff).seriousDualLicenseRevocationTriggered = .negated ∧
    (art141CommercialAndOfficialBriberyPenalty.expected distOfficialBribe).lifetimeIndustryBanTriggered = .established ∧
    (art141CommercialAndOfficialBriberyPenalty.expected { distOfficialBribe with bribedStateFunctionary := .negated }).lifetimeIndustryBanTriggered = .negated ∧
    (art141CommercialAndOfficialBriberyPenalty.expected { distOfficialBribe with bribedStateFunctionary := .undetermined }).lifetimeIndustryBanTriggered = .undetermined ∧
    (art141CommercialAndOfficialBriberyPenalty.expected hospitalNonDrugOfficialBribe).lifetimeIndustryBanTriggered = .negated ∧
    (art141CommercialAndOfficialBriberyPenalty.expected distNonDrugOfficialBribe).lifetimeIndustryBanTriggered = .negated ∧
    (art142IndividualBribeTakingPenalty.expected
      ⟨.established, .negated, .negated⟩).enterpriseFiveYearIndustryBanTriggered = .negated ∧
    (art142IndividualBribeTakingPenalty.expected
      ⟨.negated, .established, .established⟩).medicalPracticeCertRevocationTriggered = .established ∧
    (art142IndividualBribeTakingPenalty.expected
      ⟨.negated, .established, .established⟩).enterpriseFiveYearIndustryBanTriggered = .negated ∧
    (art142IndividualBribeTakingPenalty.expected
      ⟨.established, .negated, .undetermined⟩).enterpriseFiveYearIndustryBanTriggered = .undetermined ∧
    (art142IndividualBribeTakingPenalty.expected
      ⟨.negated, .established, .undetermined⟩).medicalPracticeCertRevocationTriggered = .undetermined := by
  decide

/-- 第 143 条：编造散布虚假药品安全信息构成违反治安管理行为之治安处罚要件。 -/
@[legal_model] structure Art143Facts where
  fabricatedOrSpreadFalseDrugSafetyInfo : FactStatus
  constitutesPublicSecurityViolation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art143FalseInfoPublicSecurityPenalty : LegalModel (Art143Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 143) "1"
      "违反本法规定，编造、散布虚假药品安全信息，构成违反治安管理行为的，由公安机关依法给予治安管理处罚。")
    "违反第107条第3款编造、散布虚假药品安全信息且构成违反治安管理行为的，由公安机关依法给予治安管理处罚。"
    "若构成犯罪，依据第114条追究刑事责任。"
    (fun f => f.fabricatedOrSpreadFalseDrugSafetyInfo.and f.constitutesPublicSecurityViolation)
    (externalFacts := ["是否编造或散布虚假药品安全信息", "是否构成违反治安管理行为"])

theorem art143_false_info_penalty_iff (f : Art143Facts) :
    (art143FalseInfoPublicSecurityPenalty.expected f = .established ↔
      f.fabricatedOrSpreadFalseDrugSafetyInfo = .established ∧
      f.constitutesPublicSecurityViolation = .established) ∧
    (art143FalseInfoPublicSecurityPenalty.expected f = .negated ↔
      f.fabricatedOrSpreadFalseDrugSafetyInfo = .negated ∨
      f.constitutesPublicSecurityViolation = .negated) := by
  simp [art143FalseInfoPublicSecurityPenalty, LegalModel.literal, fs_and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 第 145 至 151 条：监管与地方政府失职责任、二阶 vs. 三阶处分不对称与货值计算 -/

/-- 第 145 条：药监部门、专业技术机构及其工作人员参与药品生产经营罚则要件。 -/
@[legal_model] structure Art145Facts where
  agencyOrTechInstParticipatedInDrugBusiness : FactStatus
  circumstancesSerious : FactStatus
  staffParticipatedInDrugBusiness : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art145Outcome where
  superiorRectifyAndConfiscateRevenue : FactStatus
  disciplinarySanctionTriggered : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art145RegulatoryBusinessParticipationLiability : LegalModel (Art145Facts → Art145Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 145) "1"
      "药品监督管理部门或者其设置、指定的药品专业技术机构参与药品生产经营活动的，由其上级主管机关责令改正，没收违法收入；情节严重的，对直接负责的主管人员和其他直接责任人员依法给予处分。")
    "部门或专业技术机构参与药品生产经营的由上级责令改正并没收违法收入，情节严重处分责任人员；工作人员个人参与的直接依法给予处分（不以“情节严重”为前提）。"
    "对应第111条禁止参与药品生产经营红线。"
    (fun f =>
      let disc := (f.agencyOrTechInstParticipatedInDrugBusiness.and f.circumstancesSerious).or
        f.staffParticipatedInDrugBusiness
      ⟨f.agencyOrTechInstParticipatedInDrugBusiness, disc⟩)
    (supporting := [
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 145) "2"
        "药品监督管理部门或者其设置、指定的药品专业技术机构的工作人员参与药品生产经营活动的，依法给予处分。")
        "第2款明确工作人员个人参与生产经营直接依法给予处分。"
    ])
    (externalFacts := ["部门或技术机构是否参与生产经营", "是否情节严重", "工作人员个人是否参与生产经营"])

theorem art145_staff_direct_discipline_without_seriousness (f : Art145Facts) :
    ((art145RegulatoryBusinessParticipationLiability.expected f).disciplinarySanctionTriggered = .established ↔
      (f.agencyOrTechInstParticipatedInDrugBusiness = .established ∧
       f.circumstancesSerious = .established) ∨
      f.staffParticipatedInDrugBusiness = .established) ∧
    ((art145RegulatoryBusinessParticipationLiability.expected f).disciplinarySanctionTriggered = .negated ↔
      (f.agencyOrTechInstParticipatedInDrugBusiness = .negated ∨
       f.circumstancesSerious = .negated) ∧
      f.staffParticipatedInDrugBusiness = .negated) := by
  simp [art145RegulatoryBusinessParticipationLiability, LegalModel.literal, fs_or_eq_established_iff, fs_and_eq_established_iff, fs_and_eq_negated_iff, fs_or_eq_negated_iff]

/-- 第 146 条：监督检验中违法收取检验费用退还、处分与撤销检验资格要件。 -/
@[legal_model] structure Art146Facts where
  unlawfullyChargedSupervisionInspectionFee : FactStatus
  circumstancesSerious : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art146Outcome where
  orderRefundAndDisciplineTriggered : FactStatus
  revokeInspectionQualTriggered : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art146UnlawfulInspectionFeeLiability : LegalModel (Art146Facts → Art146Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 146) "1"
      "药品监督管理部门或者其设置、指定的药品检验机构在药品监督检验中违法收取检验费用的，由政府有关部门责令退还，对直接负责的主管人员和其他直接责任人员依法给予处分；情节严重的，撤销其检验资格。")
    "监督检验中违法收费的，责令退还并处分责任人员；情节严重的撤销检验资格。"
    "对应既有模块第100条第1款抽查检验不得收取任何费用规定。"
    (fun f =>
      ⟨f.unlawfullyChargedSupervisionInspectionFee,
       f.unlawfullyChargedSupervisionInspectionFee.and f.circumstancesSerious⟩)
    (externalFacts := ["是否在药品监督检验中违法收取检验费用", "是否情节严重"])

theorem art146_unlawful_fee_iff (f : Art146Facts) :
    ((art146UnlawfulInspectionFeeLiability.expected f).revokeInspectionQualTriggered = .established ↔
      f.unlawfullyChargedSupervisionInspectionFee = .established ∧
      f.circumstancesSerious = .established) ∧
    ((art146UnlawfulInspectionFeeLiability.expected f).revokeInspectionQualTriggered = .negated ↔
      f.unlawfullyChargedSupervisionInspectionFee = .negated ∨
      f.circumstancesSerious = .negated) := by
  simp [art146UnlawfulInspectionFeeLiability, LegalModel.literal, fs_and_eq_established_iff, fs_and_eq_negated_iff]

/-- 第 147 条：药监部门违法向不符合条件对象核发临床试验/注册证书/三类许可证应当撤销并处分要件。 -/
@[legal_model] structure Art147Facts where
  unlawfullyApprovedClinicalTrial : FactStatus
  unlawfullyIssuedDrugRegistrationCert : FactStatus
  unlawfullyIssuedMfgDistOrPrepLicense : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art147UnlawfulPermitGrantLiability : LegalModel (Art147Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 147) "1"
      "违反本法规定，药品监督管理部门有下列行为之一的，应当撤销相关许可，对直接负责的主管人员和其他直接责任人员依法给予处分：\n（一）不符合条件而批准进行药物临床试验；\n（二）对不符合条件的药品颁发药品注册证书；\n（三）对不符合条件的单位颁发药品生产许可证、药品经营许可证或者医疗机构制剂许可证。")
    "药监部门不符合条件而批准临床试验、颁发药品注册证书或颁发生产/经营/医疗机构制剂许可证的，应当撤销相关许可并对责任人员依法处分。"
    "撤销许可与行政许可法第69条撤销程序相衔接。"
    (fun f => anyFactStatus
      [f.unlawfullyApprovedClinicalTrial, f.unlawfullyIssuedDrugRegistrationCert,
       f.unlawfullyIssuedMfgDistOrPrepLicense])
    (externalFacts := ["是否违规批准临床试验", "是否违规颁发药品注册证书", "是否违规颁发生产/经营/制剂许可证"])

theorem art147_revoke_and_discipline_iff (f : Art147Facts) :
    (art147UnlawfulPermitGrantLiability.expected f = .established ↔
      f.unlawfullyApprovedClinicalTrial = .established ∨
      f.unlawfullyIssuedDrugRegistrationCert = .established ∨
      f.unlawfullyIssuedMfgDistOrPrepLicense = .established) ∧
    (art147UnlawfulPermitGrantLiability.expected f = .negated ↔
      f.unlawfullyApprovedClinicalTrial = .negated ∧
      f.unlawfullyIssuedDrugRegistrationCert = .negated ∧
      f.unlawfullyIssuedMfgDistOrPrepLicense = .negated) := by
  simp [art147UnlawfulPermitGrantLiability, LegalModel.literal, fs_any_cons_established_iff, fs_any_nil, fs_any_cons_negated_iff]

/-- 公职人员处分严厉程度分级（用于精确对照第 148 条二阶与第 149 条三阶处分档次）。 -/
@[legal_model, legal_non_action] inductive OfficialSeverityTier where
  | ordinary
  | relativelySerious
  | serious
  deriving DecidableEq, Repr

@[legal_model] def officialSeverityTiers : LegalModel (List OfficialSeverityTier) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 149) "1"
      "违反本法规定，药品监督管理等部门有下列行为之一的，对直接负责的主管人员和其他直接责任人员给予记过或者记大过处分；情节较重的，给予降级或者撤职处分；情节严重的，给予开除处分：\n（一）瞒报、谎报、缓报、漏报药品安全事件；\n（二）对发现的药品安全违法行为未及时查处；\n（三）未及时发现药品安全系统性风险，或者未及时消除监督管理区域内药品安全隐患，造成严重影响；\n（四）其他不履行药品监督管理职责，造成严重不良影响或者重大损失。")
    "第148条与第149条对照采用一般、情节较重、情节严重三级公职处分严厉程度档次。"
    "第148条无独立“情节较重”中档，第149条三档严格分立且情节严重单一开除。"
    [.ordinary, .relativelySerious, .serious]

@[legal_model] def officialSeverityTierTerms : LegalModel.EnumerationMapping officialSeverityTiers :=
  officialSeverityTiers.mapAtoms [
    ("记过或者记大过", .ordinary),
    ("情节较重", .relativelySerious),
    ("情节严重", .serious)
  ]

/-- 第 148 条：县级以上地方人民政府三项失职二阶处分要件。 -/
@[legal_model] structure Art148Facts where
  concealedFalsifiedDelayedOrOmittedIncidentReport : FactStatus
  failedEliminateRegionalHazardCausingMajorIncidents : FactStatus
  ineffectiveDutyCausingSevereImpactOrMajorLoss : FactStatus
  severity : OfficialSeverityTier
  deriving DecidableEq, Repr

@[legal_model] structure Art148Outcome where
  breachTriggered : FactStatus
  demeritOrMajorDemeritTier : FactStatus
  demotionDismissalOrExpulsionTier : FactStatus
  mandatoryExpulsionOnly : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art148LocalGovDerelictionDiscipline : LegalModel (Art148Facts → Art148Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 148) "1"
      "违反本法规定，县级以上地方人民政府有下列行为之一的，对直接负责的主管人员和其他直接责任人员给予记过或者记大过处分；情节严重的，给予降级、撤职或者开除处分：\n（一）瞒报、谎报、缓报、漏报药品安全事件；\n（二）未及时消除区域性重大药品安全隐患，造成本行政区域内发生特别重大药品安全事件，或者连续发生重大药品安全事件；\n（三）履行职责不力，造成严重不良影响或者重大损失。")
    "县级以上地方政府触犯三项失职行为之一的，实行二阶处分：一般（含未达情节严重）给予记过或记大过处分；情节严重的给予降级、撤职或开除处分（未设强制单一开除档）。"
    "与第149条药监部门三阶处分（情节严重一律开除）的对比见 `art148_art149_serious_discipline_asymmetry`。"
    (fun f =>
      let breach := anyFactStatus
        [f.concealedFalsifiedDelayedOrOmittedIncidentReport,
         f.failedEliminateRegionalHazardCausingMajorIncidents,
         f.ineffectiveDutyCausingSevereImpactOrMajorLoss]
      match f.severity with
      | .ordinary | .relativelySerious => ⟨breach, breach, .negated, .negated⟩
      | .serious => ⟨breach, .negated, breach, .negated⟩)
    (externalFacts := ["是否触犯三项地方政府失职情形之一", "情节严厉程度档次"])

/-- 第 149 条：药监等部门四项失职三阶处分（情节严重一律开除）要件。 -/
@[legal_model] structure Art149Facts where
  concealedFalsifiedDelayedOrOmittedIncidentReport : FactStatus
  failedTimelyInvestigateDiscoveredViolation : FactStatus
  failedDetectSystemicRiskOrEliminateHazardCausingSevereImpact : FactStatus
  otherDerelictionCausingSevereImpactOrMajorLoss : FactStatus
  severity : OfficialSeverityTier
  deriving DecidableEq, Repr

@[legal_model] structure Art149Outcome where
  breachTriggered : FactStatus
  demeritOrMajorDemeritTier : FactStatus
  demotionOrDismissalTier : FactStatus
  mandatoryExpulsionOnly : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art149DrugAdminDerelictionDiscipline : LegalModel (Art149Facts → Art149Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 149) "1"
      "违反本法规定，药品监督管理等部门有下列行为之一的，对直接负责的主管人员和其他直接责任人员给予记过或者记大过处分；情节较重的，给予降级或者撤职处分；情节严重的，给予开除处分：\n（一）瞒报、谎报、缓报、漏报药品安全事件；\n（二）对发现的药品安全违法行为未及时查处；\n（三）未及时发现药品安全系统性风险，或者未及时消除监督管理区域内药品安全隐患，造成严重影响；\n（四）其他不履行药品监督管理职责，造成严重不良影响或者重大损失。")
    "药品监督管理等部门触犯四项失职行为之一的，实行三阶处分：一般给予记过或记大过，情节较重给予降级或撤职，情节严重的一律给予开除处分。"
    "对同一瞒报事件情节严重时，药监等部门较地方政府（第148条）承担更严格的单一开除处分。"
    (fun f =>
      let breach := anyFactStatus
        [f.concealedFalsifiedDelayedOrOmittedIncidentReport,
         f.failedTimelyInvestigateDiscoveredViolation,
         f.failedDetectSystemicRiskOrEliminateHazardCausingSevereImpact,
         f.otherDerelictionCausingSevereImpactOrMajorLoss]
      match f.severity with
      | .ordinary => ⟨breach, breach, .negated, .negated⟩
      | .relativelySerious => ⟨breach, .negated, breach, .negated⟩
      | .serious => ⟨breach, .negated, .negated, breach⟩)
    (externalFacts := ["是否触犯四项药监等部门失职情形之一", "情节严厉程度档次（一般/情节较重/情节严重）"])

theorem art149_serious_mandates_expulsion_iff (f : Art149Facts) :
    ((art149DrugAdminDerelictionDiscipline.expected f).mandatoryExpulsionOnly = .established ↔
      f.severity = .serious ∧
      (f.concealedFalsifiedDelayedOrOmittedIncidentReport = .established ∨
       f.failedTimelyInvestigateDiscoveredViolation = .established ∨
       f.failedDetectSystemicRiskOrEliminateHazardCausingSevereImpact = .established ∨
       f.otherDerelictionCausingSevereImpactOrMajorLoss = .established)) ∧
    ((art149DrugAdminDerelictionDiscipline.expected f).mandatoryExpulsionOnly = .negated ↔
      f.severity ≠ .serious ∨
      (f.concealedFalsifiedDelayedOrOmittedIncidentReport = .negated ∧
       f.failedTimelyInvestigateDiscoveredViolation = .negated ∧
       f.failedDetectSystemicRiskOrEliminateHazardCausingSevereImpact = .negated ∧
       f.otherDerelictionCausingSevereImpactOrMajorLoss = .negated)) := by
  cases hs : f.severity <;>
    simp [art149DrugAdminDerelictionDiscipline, LegalModel.literal, hs,
      fs_any_cons_established_iff, fs_any_cons_negated_iff,
      fs_any_nil_established, fs_any_nil_negated]

/-- 跨条处分梯度不对称定理（第 148 条 vs. 第 149 条）：
同样存在第（一）项“瞒报、谎报、缓报、漏报药品安全事件”且达“情节严重”时，
地方政府责任人员在第 148 条下适用降级/撤职/开除选择档（不强制单一开除），
而药监等部门责任人员在第 149 条下强制触发单一“开除”处分档。 -/
theorem art148_art149_serious_discipline_asymmetry :
    (art148LocalGovDerelictionDiscipline.expected
      ⟨.established, .negated, .negated, .serious⟩).demotionDismissalOrExpulsionTier = .established ∧
    (art148LocalGovDerelictionDiscipline.expected
      ⟨.established, .negated, .negated, .serious⟩).mandatoryExpulsionOnly = .negated ∧
    (art149DrugAdminDerelictionDiscipline.expected
      ⟨.established, .negated, .negated, .negated, .serious⟩).mandatoryExpulsionOnly = .established := by
  decide

/-- 第 150 条：药品监管人员滥用职权徇私舞弊玩忽职守处分及查处假劣药失职渎职从重处分要件。 -/
@[legal_model] structure Art150Facts where
  abusedPowerFavoritismOrNeglectedDuty : FactStatus
  derelictionInInvestigatingCounterfeitOrSubstandard : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art150Outcome where
  disciplinarySanctionTriggered : FactStatus
  aggravatedDisciplinarySanctionTriggered : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art150InspectorMalfeasanceDiscipline : LegalModel (Art150Facts → Art150Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 150) "1"
      "药品监督管理人员滥用职权、徇私舞弊、玩忽职守的，依法给予处分。")
    "药监人员滥用职权、徇私舞弊、玩忽职守的依法给予处分；查处假药、劣药违法行为有失职、渎职行为的，对药监部门直接负责的主管人员和其他直接责任人员依法从重给予处分。"
    "构成玩忽职守罪、滥用职权罪、食品药品监管渎职罪的另依第114条追刑责。"
    (fun f =>
      ⟨f.abusedPowerFavoritismOrNeglectedDuty.or f.derelictionInInvestigatingCounterfeitOrSubstandard,
       f.derelictionInInvestigatingCounterfeitOrSubstandard⟩)
    (supporting := [
      .related (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 150) "2"
        "查处假药、劣药违法行为有失职、渎职行为的，对药品监督管理部门直接负责的主管人员和其他直接责任人员依法从重给予处分。")
        "第2款明确查处假劣药失职渎职之依法从重处分。"
    ])
    (externalFacts := ["药监人员是否滥用职权/徇私舞弊/玩忽职守", "查处假劣药违法行为是否存在失职渎职"])

theorem art150_counterfeit_dereliction_aggravated (f : Art150Facts) :
    (art150InspectorMalfeasanceDiscipline.expected f).aggravatedDisciplinarySanctionTriggered = .established →
      (art150InspectorMalfeasanceDiscipline.expected f).disciplinarySanctionTriggered = .established := by
  intro h
  simp only [art150InspectorMalfeasanceDiscipline, LegalModel.literal,
    fs_or_eq_established_iff] at h ⊢
  exact Or.inr h

/-- 第 151 条：第十一章货值金额按标价优先、无标价按同类药品市场价格折算要件（整数“分”）。 -/
@[legal_model] structure Art151Facts where
  markedPriceFen : Option Nat
  similarDrugMarketPriceFen : Option Nat
  deriving DecidableEq, Repr

@[legal_model] def art151GoodsValueCalculation : LegalModel (Art151Facts → Option Nat) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 151) "1"
      "本章规定的货值金额以违法生产、销售药品的标价计算；没有标价的，按照同类药品的市场价格计算。")
    "第十一章货值金额优先采用违法生产、销售药品的标价计算；无标价时回退同类药品市场价格；二者皆无核定值时返回 `none`（fail-closed）。"
    "标价与市场价均以精确整数“分”表示；涉及第129条违法购进或第135条应召回药品无零售标价时的实务估价口径需外部价格认定。"
    (fun f =>
      match f.markedPriceFen with
      | some p => some p
      | none => f.similarDrugMarketPriceFen)
    (externalFacts := ["违法生产销售药品标价（分，可空）", "同类药品市场价格（分，可空）"])

theorem art151_goods_value_pricing_fallback (p m : Nat) :
    art151GoodsValueCalculation.expected ⟨some p, some m⟩ = some p ∧
    art151GoodsValueCalculation.expected ⟨none, some m⟩ = some m ∧
    art151GoodsValueCalculation.expected ⟨none, none⟩ = none := by
  exact ⟨rfl, rfl, rfl⟩

/-! ## 第十二章：附则（第 152 至 155 条） -/

/-- 第 152 条：中药材种植、采集和饲养管理适用有关法律法规要件。 -/
@[legal_model] structure Art152Facts where
  isHerbalPlantingCollectionOrBreeding : FactStatus
  compliesWithRelevantLawsAndRegs : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art152HerbalCultivationCrossRef : LegalModel (Art152Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 152) "1"
      "中药材种植、采集和饲养的管理，依照有关法律、法规的规定执行。")
    "中药材种植、采集和饲养等上游农业/生态环节适用农业、野生动植物保护、中医药法等有关法律法规。"
    "中药材发运包装、零售标明产地与集贸市场出售仍受本法第48、58、60条规范。"
    (fun f => f.isHerbalPlantingCollectionOrBreeding.not.or f.compliesWithRelevantLawsAndRegs)
    (externalFacts := ["是否属中药材种植/采集/饲养管理活动", "是否符合有关法律法规规定"])

theorem art152_herbal_cultivation_iff (f : Art152Facts) :
    (art152HerbalCultivationCrossRef.expected f = .established ↔
      f.isHerbalPlantingCollectionOrBreeding = .negated ∨
      f.compliesWithRelevantLawsAndRegs = .established) ∧
    (art152HerbalCultivationCrossRef.expected f = .negated ↔
      f.isHerbalPlantingCollectionOrBreeding = .established ∧
      f.compliesWithRelevantLawsAndRegs = .negated) := by
  simp [art152HerbalCultivationCrossRef, LegalModel.literal, fs_or_eq_established_iff, fs_not_eq_established_iff, fs_or_eq_negated_iff, fs_not_eq_negated_iff]

/-- 第 153 条：地区性民间习用药材管理办法联合制定主体要件。 -/
@[legal_model] structure Art153Facts where
  isRegionalFolkMedicinalMaterial : FactStatus
  compliesWithJointDrugAdminAndTcmMeasures : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art153RegionalFolkHerbsMeasures : LegalModel (Art153Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 153) "1"
      "地区性民间习用药材的管理办法，由国务院药品监督管理部门会同国务院中医药主管部门制定。")
    "地区性民间习用药材的管理办法由国务院药监部门会同国务院中医药主管部门联合制定，相关活动须遵其办法执行。"
    "区别于第63条新发现和从境外引种药材须国务院药监部门单方批准方可销售。"
    (fun f => f.isRegionalFolkMedicinalMaterial.not.or f.compliesWithJointDrugAdminAndTcmMeasures)
    (externalFacts := ["是否属地区性民间习用药材", "是否符合国务院药监与中医药主管部门联合制定的管理办法"])

theorem art153_folk_herbs_iff (f : Art153Facts) :
    (art153RegionalFolkHerbsMeasures.expected f = .established ↔
      f.isRegionalFolkMedicinalMaterial = .negated ∨
      f.compliesWithJointDrugAdminAndTcmMeasures = .established) ∧
    (art153RegionalFolkHerbsMeasures.expected f = .negated ↔
      f.isRegionalFolkMedicinalMaterial = .established ∧
      f.compliesWithJointDrugAdminAndTcmMeasures = .negated) := by
  simp [art153RegionalFolkHerbsMeasures, LegalModel.literal, fs_or_eq_established_iff, fs_not_eq_established_iff, fs_or_eq_negated_iff, fs_not_eq_negated_iff]

/-- 第 154 条：解放军和武警部队执行本法具体办法制定授权要件。 -/
@[legal_model] structure Art154Facts where
  isPlaOrArmedPoliceUnit : FactStatus
  compliesWithStateCouncilAndCmcMeasures : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art154MilitaryImplementationMeasures : LegalModel (Art154Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 154) "1"
      "中国人民解放军和中国人民武装警察部队执行本法的具体办法，由国务院、中央军事委员会依据本法制定。")
    "中国人民解放军和中国人民武装警察部队执行本法的具体办法由国务院、中央军事委员会依据本法联合制定。"
    "军队和武警部队医药卫生机构药品管理须遵守该专项办法。"
    (fun f => f.isPlaOrArmedPoliceUnit.not.or f.compliesWithStateCouncilAndCmcMeasures)
    (externalFacts := ["主体是否为解放军或武警部队单位", "是否符合国务院、中央军委依据本法制定的具体办法"])

theorem art154_military_measures_iff (f : Art154Facts) :
    (art154MilitaryImplementationMeasures.expected f = .established ↔
      f.isPlaOrArmedPoliceUnit = .negated ∨
      f.compliesWithStateCouncilAndCmcMeasures = .established) ∧
    (art154MilitaryImplementationMeasures.expected f = .negated ↔
      f.isPlaOrArmedPoliceUnit = .established ∧
      f.compliesWithStateCouncilAndCmcMeasures = .negated) := by
  simp [art154MilitaryImplementationMeasures, LegalModel.literal, fs_or_eq_established_iff, fs_not_eq_established_iff, fs_or_eq_negated_iff, fs_not_eq_negated_iff]

/-- 第 155 条：2019 年修订版自 2019 年 12 月 1 日起施行精确公历时间边界要件。 -/
@[legal_model] structure Art155Facts where
  evaluationDate : Ymd
  deriving DecidableEq, Repr

@[legal_model] def art155EffectiveDateGate : LegalModel (Art155Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_007", "2019-12-01"⟩ (.ordinary 155) "1"
      "本法自2019年12月1日起施行。")
    "2019年修订《中华人民共和国药品管理法》自2019年12月1日（含当日）起施行；此前日期不适用本修订文本，无效公历日期保持未决（fail-closed）。"
    "基于 `CnLaw.Kernel.TimePeriod.Ymd.valid` 与 `Ymd.le` 精确判定。"
    (fun f =>
      if !f.evaluationDate.valid then .undetermined
      else FactStatus.ofBool (drugLawEffectiveDate.le f.evaluationDate))
    (externalFacts := ["核查或行为发生的公历日期"])

theorem art155_effective_date_exact_boundary :
    art155EffectiveDateGate.expected ⟨⟨2019, 11, 30⟩⟩ = .negated ∧
    art155EffectiveDateGate.expected ⟨⟨2019, 12, 1⟩⟩ = .established ∧
    art155EffectiveDateGate.expected ⟨⟨2019, 2, 29⟩⟩ = .undetermined := by
  decide

/-! ## 全输出字段三态普遍刻画定理（第 139 至 143、145 至 155 条） -/

theorem art139_to_art155_full_tristate_spec
    (f139 : Art139Facts) (f140 : Art140Facts) (f141 : Art141Facts) (f142 : Art142Facts)
    (f143 : Art143Facts) (f145 : Art145Facts) (f146 : Art146Facts) (f147 : Art147Facts)
    (f148 : Art148Facts) (f149 : Art149Facts) (f150 : Art150Facts) (f151 : Art151Facts)
    (f152 : Art152Facts) (f153 : Art153Facts) (f154 : Art154Facts) (f155 : Art155Facts) :
    (art139PenaltyJurisdiction.expected f139 = .negated ↔
      f139.penaltyAuthorityIsCountyOrAboveDrugAdminPerDuty = .negated ∨
      (f139.involvesLicenseRevocationOrCancellation = .established ∧
       f139.decidedByOriginalApprovingOrIssuingDept = .negated)) ∧
    ((art140UnlawfulHiringPenalty.expected f140).orderDismissalTriggered =
      f140.hiredPersonnelInViolationOfThisLaw) ∧
    ((art140UnlawfulHiringPenalty.expected f140).fineInRange =
      f140.hiredPersonnelInViolationOfThisLaw.and (inFineRangeFen f140.fineFen 5000000 20000000)) ∧
    ((art141CommercialAndOfficialBriberyPenalty.expected f141).marketRegFineInRange =
      (((f141.isMahManufacturerOrDistributor.or f141.isMedicalInstitution).and
          f141.kickbackInDrugProcurementOrSales).or
       ((f141.isMahManufacturerOrDistributor.or f141.isEnterpriseAgent).and
          f141.bribedMedicalInstitutionStaff)).and
        (inFineRangeFen f141.fineFen 30000000 300000000)) ∧
    ((art141CommercialAndOfficialBriberyPenalty.expected f141).seriousDualLicenseRevocationTriggered =
      f141.isMahManufacturerOrDistributor.and
        ((f141.kickbackInDrugProcurementOrSales.or f141.bribedMedicalInstitutionStaff).and
          f141.circumstancesSerious)) ∧
    ((art141CommercialAndOfficialBriberyPenalty.expected f141).lifetimeIndustryBanTriggered =
      f141.isMahManufacturerOrDistributor.and
        (f141.inDrugResearchMfgOrDistribution.and f141.bribedStateFunctionary)) ∧
    ((art142IndividualBribeTakingPenalty.expected f142).enterpriseFiveYearIndustryBanTriggered = .established ↔
      f142.enterpriseStaffReceivedBribe = .established ∧ f142.circumstancesSerious = .established) ∧
    ((art142IndividualBribeTakingPenalty.expected f142).enterpriseFiveYearIndustryBanTriggered = .negated ↔
      f142.enterpriseStaffReceivedBribe = .negated ∨ f142.circumstancesSerious = .negated) ∧
    ((art142IndividualBribeTakingPenalty.expected f142).medicalPracticeCertRevocationTriggered = .established ↔
      f142.medicalInstStaffReceivedBribe = .established ∧ f142.circumstancesSerious = .established) ∧
    ((art142IndividualBribeTakingPenalty.expected f142).medicalPracticeCertRevocationTriggered = .negated ↔
      f142.medicalInstStaffReceivedBribe = .negated ∨ f142.circumstancesSerious = .negated) ∧
    (art143FalseInfoPublicSecurityPenalty.expected f143 = .negated ↔
      f143.fabricatedOrSpreadFalseDrugSafetyInfo = .negated ∨
      f143.constitutesPublicSecurityViolation = .negated) ∧
    ((art145RegulatoryBusinessParticipationLiability.expected f145).superiorRectifyAndConfiscateRevenue =
      f145.agencyOrTechInstParticipatedInDrugBusiness) ∧
    ((art145RegulatoryBusinessParticipationLiability.expected f145).disciplinarySanctionTriggered = .negated ↔
      (f145.agencyOrTechInstParticipatedInDrugBusiness = .negated ∨
       f145.circumstancesSerious = .negated) ∧
      f145.staffParticipatedInDrugBusiness = .negated) ∧
    ((art146UnlawfulInspectionFeeLiability.expected f146).orderRefundAndDisciplineTriggered =
      f146.unlawfullyChargedSupervisionInspectionFee) ∧
    ((art146UnlawfulInspectionFeeLiability.expected f146).revokeInspectionQualTriggered = .negated ↔
      f146.unlawfullyChargedSupervisionInspectionFee = .negated ∨ f146.circumstancesSerious = .negated) ∧
    (art147UnlawfulPermitGrantLiability.expected f147 = .negated ↔
      f147.unlawfullyApprovedClinicalTrial = .negated ∧
      f147.unlawfullyIssuedDrugRegistrationCert = .negated ∧
      f147.unlawfullyIssuedMfgDistOrPrepLicense = .negated) ∧
    ((art148LocalGovDerelictionDiscipline.expected f148).breachTriggered = .established ↔
      f148.concealedFalsifiedDelayedOrOmittedIncidentReport = .established ∨
      f148.failedEliminateRegionalHazardCausingMajorIncidents = .established ∨
      f148.ineffectiveDutyCausingSevereImpactOrMajorLoss = .established) ∧
    ((art148LocalGovDerelictionDiscipline.expected f148).breachTriggered = .negated ↔
      f148.concealedFalsifiedDelayedOrOmittedIncidentReport = .negated ∧
      f148.failedEliminateRegionalHazardCausingMajorIncidents = .negated ∧
      f148.ineffectiveDutyCausingSevereImpactOrMajorLoss = .negated) ∧
    ((art148LocalGovDerelictionDiscipline.expected f148).demeritOrMajorDemeritTier =
      if f148.severity == .serious then .negated
      else (art148LocalGovDerelictionDiscipline.expected f148).breachTriggered) ∧
    ((art148LocalGovDerelictionDiscipline.expected f148).demotionDismissalOrExpulsionTier =
      if f148.severity == .serious then
        (art148LocalGovDerelictionDiscipline.expected f148).breachTriggered
      else .negated) ∧
    ((art148LocalGovDerelictionDiscipline.expected f148).mandatoryExpulsionOnly = .negated) ∧
    ((art149DrugAdminDerelictionDiscipline.expected f149).breachTriggered = .established ↔
      f149.concealedFalsifiedDelayedOrOmittedIncidentReport = .established ∨
      f149.failedTimelyInvestigateDiscoveredViolation = .established ∨
      f149.failedDetectSystemicRiskOrEliminateHazardCausingSevereImpact = .established ∨
      f149.otherDerelictionCausingSevereImpactOrMajorLoss = .established) ∧
    ((art149DrugAdminDerelictionDiscipline.expected f149).breachTriggered = .negated ↔
      f149.concealedFalsifiedDelayedOrOmittedIncidentReport = .negated ∧
      f149.failedTimelyInvestigateDiscoveredViolation = .negated ∧
      f149.failedDetectSystemicRiskOrEliminateHazardCausingSevereImpact = .negated ∧
      f149.otherDerelictionCausingSevereImpactOrMajorLoss = .negated) ∧
    ((art149DrugAdminDerelictionDiscipline.expected f149).demeritOrMajorDemeritTier =
      if f149.severity == .ordinary then
        (art149DrugAdminDerelictionDiscipline.expected f149).breachTriggered
      else .negated) ∧
    ((art149DrugAdminDerelictionDiscipline.expected f149).demotionOrDismissalTier =
      if f149.severity == .relativelySerious then
        (art149DrugAdminDerelictionDiscipline.expected f149).breachTriggered
      else .negated) ∧
    ((art149DrugAdminDerelictionDiscipline.expected f149).mandatoryExpulsionOnly =
      if f149.severity == .serious then
        (art149DrugAdminDerelictionDiscipline.expected f149).breachTriggered
      else .negated) ∧
    ((art150InspectorMalfeasanceDiscipline.expected f150).disciplinarySanctionTriggered = .established ↔
      f150.abusedPowerFavoritismOrNeglectedDuty = .established ∨
      f150.derelictionInInvestigatingCounterfeitOrSubstandard = .established) ∧
    ((art150InspectorMalfeasanceDiscipline.expected f150).disciplinarySanctionTriggered = .negated ↔
      f150.abusedPowerFavoritismOrNeglectedDuty = .negated ∧
      f150.derelictionInInvestigatingCounterfeitOrSubstandard = .negated) ∧
    ((art150InspectorMalfeasanceDiscipline.expected f150).aggravatedDisciplinarySanctionTriggered =
      f150.derelictionInInvestigatingCounterfeitOrSubstandard) ∧
    (art151GoodsValueCalculation.expected f151 =
      match f151.markedPriceFen with | some p => some p | none => f151.similarDrugMarketPriceFen) ∧
    (art152HerbalCultivationCrossRef.expected f152 = .negated ↔
      f152.isHerbalPlantingCollectionOrBreeding = .established ∧
      f152.compliesWithRelevantLawsAndRegs = .negated) ∧
    (art153RegionalFolkHerbsMeasures.expected f153 = .negated ↔
      f153.isRegionalFolkMedicinalMaterial = .established ∧
      f153.compliesWithJointDrugAdminAndTcmMeasures = .negated) ∧
    (art154MilitaryImplementationMeasures.expected f154 = .negated ↔
      f154.isPlaOrArmedPoliceUnit = .established ∧
      f154.compliesWithStateCouncilAndCmcMeasures = .negated) ∧
    (art155EffectiveDateGate.expected f155 = .established ↔
      f155.evaluationDate.valid = true ∧ drugLawEffectiveDate.le f155.evaluationDate = true) ∧
    (art155EffectiveDateGate.expected f155 = .negated ↔
      f155.evaluationDate.valid = true ∧ drugLawEffectiveDate.le f155.evaluationDate = false) := by
  have h148 :
      ((art148LocalGovDerelictionDiscipline.expected f148).breachTriggered = .established ↔
        f148.concealedFalsifiedDelayedOrOmittedIncidentReport = .established ∨
        f148.failedEliminateRegionalHazardCausingMajorIncidents = .established ∨
        f148.ineffectiveDutyCausingSevereImpactOrMajorLoss = .established) ∧
      ((art148LocalGovDerelictionDiscipline.expected f148).breachTriggered = .negated ↔
        f148.concealedFalsifiedDelayedOrOmittedIncidentReport = .negated ∧
        f148.failedEliminateRegionalHazardCausingMajorIncidents = .negated ∧
        f148.ineffectiveDutyCausingSevereImpactOrMajorLoss = .negated) ∧
      ((art148LocalGovDerelictionDiscipline.expected f148).demeritOrMajorDemeritTier =
        if f148.severity == .serious then .negated
        else (art148LocalGovDerelictionDiscipline.expected f148).breachTriggered) ∧
      ((art148LocalGovDerelictionDiscipline.expected f148).demotionDismissalOrExpulsionTier =
        if f148.severity == .serious then
          (art148LocalGovDerelictionDiscipline.expected f148).breachTriggered
        else .negated) ∧
      ((art148LocalGovDerelictionDiscipline.expected f148).mandatoryExpulsionOnly = .negated) := by
    cases hs : f148.severity <;>
      simp [art148LocalGovDerelictionDiscipline, LegalModel.literal, hs,
        fs_any_cons_established_iff, fs_any_cons_negated_iff, fs_any_nil]
  have h149 :
      ((art149DrugAdminDerelictionDiscipline.expected f149).breachTriggered = .established ↔
        f149.concealedFalsifiedDelayedOrOmittedIncidentReport = .established ∨
        f149.failedTimelyInvestigateDiscoveredViolation = .established ∨
        f149.failedDetectSystemicRiskOrEliminateHazardCausingSevereImpact = .established ∨
        f149.otherDerelictionCausingSevereImpactOrMajorLoss = .established) ∧
      ((art149DrugAdminDerelictionDiscipline.expected f149).breachTriggered = .negated ↔
        f149.concealedFalsifiedDelayedOrOmittedIncidentReport = .negated ∧
        f149.failedTimelyInvestigateDiscoveredViolation = .negated ∧
        f149.failedDetectSystemicRiskOrEliminateHazardCausingSevereImpact = .negated ∧
        f149.otherDerelictionCausingSevereImpactOrMajorLoss = .negated) ∧
      ((art149DrugAdminDerelictionDiscipline.expected f149).demeritOrMajorDemeritTier =
        if f149.severity == .ordinary then
          (art149DrugAdminDerelictionDiscipline.expected f149).breachTriggered
        else .negated) ∧
      ((art149DrugAdminDerelictionDiscipline.expected f149).demotionOrDismissalTier =
        if f149.severity == .relativelySerious then
          (art149DrugAdminDerelictionDiscipline.expected f149).breachTriggered
        else .negated) ∧
      ((art149DrugAdminDerelictionDiscipline.expected f149).mandatoryExpulsionOnly =
        if f149.severity == .serious then
          (art149DrugAdminDerelictionDiscipline.expected f149).breachTriggered
        else .negated) := by
    cases hs : f149.severity <;>
      simp [art149DrugAdminDerelictionDiscipline, LegalModel.literal, hs,
        fs_any_cons_established_iff, fs_any_cons_negated_iff, fs_any_nil]
  have h155 :
      (art155EffectiveDateGate.expected f155 = .established ↔
        f155.evaluationDate.valid = true ∧ drugLawEffectiveDate.le f155.evaluationDate = true) ∧
      (art155EffectiveDateGate.expected f155 = .negated ↔
        f155.evaluationDate.valid = true ∧ drugLawEffectiveDate.le f155.evaluationDate = false) := by
    cases hv : f155.evaluationDate.valid <;>
      simp [art155EffectiveDateGate, LegalModel.literal, hv,
        fs_ofBool_eq_established_iff, fs_ofBool_eq_negated_iff]
  simp [art139PenaltyJurisdiction, art140UnlawfulHiringPenalty,
    art141CommercialAndOfficialBriberyPenalty, art142IndividualBribeTakingPenalty,
    art143FalseInfoPublicSecurityPenalty, art145RegulatoryBusinessParticipationLiability,
    art146UnlawfulInspectionFeeLiability, art147UnlawfulPermitGrantLiability,
    art150InspectorMalfeasanceDiscipline, art151GoodsValueCalculation,
    art152HerbalCultivationCrossRef, art153RegionalFolkHerbsMeasures,
    art154MilitaryImplementationMeasures, LegalModel.literal,
    fs_and_eq_established_iff, fs_and_eq_negated_iff,
    fs_or_eq_established_iff, fs_or_eq_negated_iff,
    fs_not_eq_negated_iff,
    fs_any_cons_negated_iff, fs_any_nil_negated,
    h148, h149, h155]

end CnLaw.Semantics.Administrative.DrugAdministrationDisjoint.OfficialLiabilityAndSupplementary
