import CnLaw.Semantics.Economic.CivilAviation.Part2Common

/-!
# 《中华人民共和国民用航空法》第十六章附则（第257–262条）

- 官方法源：《中华人民共和国民用航空法》（2025年12月27日修订，2026年7月1日起施行，`cn_05_024`）。
- 覆盖范围：第十六章附则全部 **6 条**（第257–262条）。
- 建模要点：
  1. 第257条：政府性基金设立与国务院规定具体执行期限；
  2. 第258条：**无人驾驶航空器特别法优先**（国务院、中央军事委员会另有规定从其规定）及国家空中交通管理机构空域/飞行管理规章制定权；
  3. 第259条：国际民航公约第83条之二（Article 83 bis）监管职责转移——中国籍航空器由境外主营业地/永久居所运营人租用/包用/互换运营时，依政府协定转移四项法定监管职责（飞行管理、无线电台执照、适航证书、机组人员执照）并相应解除我国责任；
  4. 第260条：国际条约优先适用（我国声明保留条款除外）及法律和条约均无规定时补充适用国际惯例；
  5. 第261条：对民航运输和航空器制造领域歧视性措施的对等反制措施；
  6. 第262条：本法自 **2026年7月1日** 起施行的精确公历边界校验（`Ymd` 序数校验，不重复声明 `@[legal_edition_family]`）。
-/

namespace CnLaw.Semantics.Economic.CivilAviation.SupplementaryProvisions

open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.TimePeriod CnLaw.LegalModel
open CnLaw.Semantics.Economic.CivilAviation.Part2Common

/-! ## 第257–258条：政府性基金与无人驾驶航空器特别法优先 -/

/-- 第257条：国家根据民用航空事业发展需要设立政府性基金，具体执行期限由国务院规定。 -/
@[legal_model] def art257GovernmentAviationFund :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 257, "1"⟩, "国家根据民用航空事业发展需要设立政府性基金，具体执行期限由国务院规定。"⟩
    "政府性基金征收与存续须同时具备国家依法设立且处于国务院规定的具体执行期限内。"
    "执行期限届满后不得超期征收。"
    (externalFacts := ["属于国家依法设立的民航发展政府性基金、处于国务院规定的具体执行期限内。"])
    (fun fundLawfullyEstablished withinStateCouncilPeriod =>
      fundLawfullyEstablished.and withinStateCouncilPeriod)

/-- 第257条全称充要刻画。 -/
theorem art257_government_fund_iff (e p : FactStatus) :
    (art257GovernmentAviationFund.expected e p = .established ↔ e = .established ∧ p = .established) ∧
    (art257GovernmentAviationFund.expected e p = .negated ↔ e = .negated ∨ p = .negated) := by
  simp [art257GovernmentAviationFund, FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-- 第258条第1–2款：国务院、中央军事委员会对无人驾驶航空器另有规定的从其规定；国家空管机构依法制定空域和飞行管理规章。 -/
@[legal_model] def art258UavLexSpecialisAndAtmRulemaking :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 258, "1"⟩, "国务院、中央军事委员会对无人驾驶航空器的管理另有规定的，从其规定。"⟩
    "涉及无人驾驶航空器且国务院、中央军委另有特别规定（如《无人驾驶航空器飞行管理暂行条例》）的，特别规定优先适用，排除本法一般冲突条款；同时国家空中交通管理机构依法制定空域与飞行管理规章。"
    "三输出分别对应：适用无人驾驶航空器特别规定、适用本法一般规定、国家空管机构规章合法有效。"
    (supporting := [
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 258, "2"⟩, "国家空中交通管理机构依照法律、行政法规和国家有关规定，制定空域和飞行管理有关规章。"⟩ "第2款国家空管机构制定空域与飞行管理规章权。"])
    (externalFacts := ["涉及无人驾驶航空器管理、国务院中央军委另有特别规定、国家空管机构依照法律法规及国家规定制定规章。"])
    (fun isUavMatter specialUavRegulationExists atmRulemakingLawful =>
      let applySpecial := isUavMatter.and specialUavRegulationExists
      let applyGeneral := isUavMatter.not.or specialUavRegulationExists.not
      (applySpecial, applyGeneral, atmRulemakingLawful))

/-- 第258条全称充要刻画。 -/
theorem art258_uav_lex_specialis_iff (u sp atm : FactStatus) :
    ((art258UavLexSpecialisAndAtmRulemaking.expected u sp atm).1 = .established ↔
      u = .established ∧ sp = .established) ∧
    ((art258UavLexSpecialisAndAtmRulemaking.expected u sp atm).1 = .negated ↔
      u = .negated ∨ sp = .negated) ∧
    ((art258UavLexSpecialisAndAtmRulemaking.expected u sp atm).2.1 = .established ↔
      u = .negated ∨ sp = .negated) ∧
    ((art258UavLexSpecialisAndAtmRulemaking.expected u sp atm).2.1 = .negated ↔
      u = .established ∧ sp = .established) ∧
    ((art258UavLexSpecialisAndAtmRulemaking.expected u sp atm).2.2 = .established ↔ atm = .established) ∧
    ((art258UavLexSpecialisAndAtmRulemaking.expected u sp atm).2.2 = .negated ↔ atm = .negated) := by
  simp [art258UavLexSpecialisAndAtmRulemaking, FactStatus.and_eq_established_iff,
    and_eq_negated_iff, or_eq_established_iff, FactStatus.or_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff]

/-! ## 第259–262条：监管职责转移（83条之二）、国际条约与惯例、对等反制及施行日期 -/

/-- 第259条明列可依双边协定转移至外国的四项法定监管职责与义务。 -/
@[legal_model, legal_non_action] inductive Art259TransferableOversightDuty where
  | flightManagement
  | radioStationLicense
  | airworthinessCertificate
  | crewLicense
  deriving DecidableEq, Repr

/-- 第259条四项可转移监管职责清单。 -/
@[legal_model] def art259TransferableDuties :
    LegalModel (List Art259TransferableOversightDuty) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 259, "1"⟩, "取得中华人民共和国国籍的民用航空器，由在其他国家有主营业地或者永久居所的运营人根据租用、包用或者互换民用航空器的协议或者其他类似协议运营的，中华人民共和国政府可以按照与该外国政府签订的协定、协议，将本法规定的飞行管理、无线电台执照、适航证书以及机组人员执照的管理职责和义务转移至该外国，中华人民共和国对已转移的职责和义务的责任相应解除。"⟩
    "仅限飞行管理、无线电台执照、适航证书以及机组人员执照四项监管职责可依第259条双边政府协定转移，且我国责任仅就“已转移的”职责相应解除。"
    "对应《国际民用航空公约》第83条之二机制。"
    [.flightManagement, .radioStationLicense, .airworthinessCertificate, .crewLicense]

/-- 第259条四项监管职责词项映射。 -/
@[legal_model] def art259TransferableDutyTerms :
    LegalModel.EnumerationMapping art259TransferableDuties :=
  art259TransferableDuties.mapAtoms [
    ("飞行管理", .flightManagement),
    ("无线电台执照", .radioStationLicense),
    ("适航证书", .airworthinessCertificate),
    ("机组人员执照", .crewLicense)
  ]

/-- 第259条监管职责转移与责任解除核验输入。 -/
@[legal_model] structure Art259TransferFacts where
  hasPrcNationality : FactStatus
  operatorHasForeignPrincipalOfficeOrResidence : FactStatus
  operatedUnderLeaseCharterInterchangeOrSimilar : FactStatus
  bilateralTransferAgreementCoversDuty : Art259TransferableOversightDuty → FactStatus
  duty : Art259TransferableOversightDuty

/-- 第259条：中国籍航空器境外运营监管职责转移合法性及我国相应责任解除。 -/
@[legal_model] def art259OversightTransferAndRelease :
    LegalModel (Art259TransferFacts → FactStatus × FactStatus) :=
  LegalModel.literal
    art259TransferableDuties.reading.source
    "中国籍航空器由在外国有主营业地或永久居所的运营人依租用/包用/互换或类似协议运营，且两国政府协定涵盖拟转移的该项法定职责时，职责可依法转移至该外国，同时我国对该已转移职责的责任相应解除。"
    "两输出分别为职责转移合法成立、我国对已转移职责的责任相应解除。"
    (externalFacts := ["取得中国国籍、运营人在他国有主营业地或永久居所、依租用包用互换或类似协议运营、两国政府协定对四项法定监管职责各自的涵盖状态、拟转移职责项。"])
    (fun f =>
      let transferred :=
        f.hasPrcNationality.and
          (f.operatorHasForeignPrincipalOfficeOrResidence.and
            (f.operatedUnderLeaseCharterInterchangeOrSimilar.and
              (f.bilateralTransferAgreementCoversDuty f.duty)))
      (transferred, transferred))

/-- 第259条全称充要刻画。 -/
theorem art259_oversight_transfer_iff (f : Art259TransferFacts) :
    ((art259OversightTransferAndRelease.expected f).1 = .established ↔
      f.hasPrcNationality = .established ∧
      f.operatorHasForeignPrincipalOfficeOrResidence = .established ∧
      f.operatedUnderLeaseCharterInterchangeOrSimilar = .established ∧
      f.bilateralTransferAgreementCoversDuty f.duty = .established) ∧
    ((art259OversightTransferAndRelease.expected f).1 = .negated ↔
      f.hasPrcNationality = .negated ∨
      f.operatorHasForeignPrincipalOfficeOrResidence = .negated ∨
      f.operatedUnderLeaseCharterInterchangeOrSimilar = .negated ∨
      f.bilateralTransferAgreementCoversDuty f.duty = .negated) ∧
    ((art259OversightTransferAndRelease.expected f).2 = .established ↔
      f.hasPrcNationality = .established ∧
      f.operatorHasForeignPrincipalOfficeOrResidence = .established ∧
      f.operatedUnderLeaseCharterInterchangeOrSimilar = .established ∧
      f.bilateralTransferAgreementCoversDuty f.duty = .established) ∧
    ((art259OversightTransferAndRelease.expected f).2 = .negated ↔
      f.hasPrcNationality = .negated ∨
      f.operatorHasForeignPrincipalOfficeOrResidence = .negated ∨
      f.operatedUnderLeaseCharterInterchangeOrSimilar = .negated ∨
      f.bilateralTransferAgreementCoversDuty f.duty = .negated) := by
  simp [art259OversightTransferAndRelease, FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-- 第260条第1–2款：我国缔结或参加的国际条约与本法不同时优先适用条约（我国声明保留条款除外）；我国法律与条约均无规定时可适用国际惯例。 -/
@[legal_model] def art260TreatySupremacyAndCustom :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 260, "1"⟩, "中华人民共和国缔结或者参加的国际条约同本法有不同规定的，适用国际条约的规定；但是，中华人民共和国声明保留的条款除外。"⟩
    "国际条约由我国缔结或参加、与本法存在不同规定且非我国声明保留条款时，优先适用该国际条约；我国法律及缔结/参加的国际条约均无规定时，可以补充适用国际惯例。"
    "适用国际惯例同时受第219条公共利益保留约束。"
    (supporting := [
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 260, "2"⟩, "中华人民共和国法律和中华人民共和国缔结或者参加的国际条约没有规定的，可以适用国际惯例。"⟩ "第2款法律与条约均无规定时补充适用国际惯例。"])
    (externalFacts := ["属于我国缔结或参加的国际条约、条约与本法有不同规定、属于我国声明保留的条款、我国法律已有规定、条约已有规定。"])
    (fun treatyBindingOnPrc differsFromThisLaw prcReservedClause prcLawProvides treatyProvides =>
      let applyTreaty := treatyBindingOnPrc.and (differsFromThisLaw.and prcReservedClause.not)
      let mayApplyCustom := prcLawProvides.not.and treatyProvides.not
      (applyTreaty, mayApplyCustom))

/-- 第260条全称充要刻画。 -/
theorem art260_treaty_supremacy_iff (tb diff res lp tp : FactStatus) :
    ((art260TreatySupremacyAndCustom.expected tb diff res lp tp).1 = .established ↔
      tb = .established ∧ diff = .established ∧ res = .negated) ∧
    ((art260TreatySupremacyAndCustom.expected tb diff res lp tp).1 = .negated ↔
      tb = .negated ∨ diff = .negated ∨ res = .established) ∧
    ((art260TreatySupremacyAndCustom.expected tb diff res lp tp).2 = .established ↔
      lp = .negated ∧ tp = .negated) ∧
    ((art260TreatySupremacyAndCustom.expected tb diff res lp tp).2 = .negated ↔
      lp = .established ∨ tp = .established) := by
  simp [art260TreatySupremacyAndCustom, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff]

/-- 第261条：任何国家或地区在民航运输和航空器制造领域对我国采取歧视性禁止、限制或其他类似措施的，我国可根据实际情况采取相应措施。 -/
@[legal_model] def art261ReciprocalCountermeasures :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 261, "1"⟩, "任何国家或者地区在民用航空运输和民用航空器制造相关领域对中华人民共和国采取歧视性的禁止、限制或者其他类似措施的，中华人民共和国可以根据实际情况对有关国家或者地区采取相应的措施。"⟩
    "外国或地区在民航运输或航空器制造相关领域对我国采取歧视性禁止、限制或类似措施，且符合我国根据实际情况审定需要时，触发对等相应措施权限。"
    "限民用航空运输与民用航空器制造相关领域。"
    (externalFacts := ["属于民航运输或航空器制造相关领域、对我国采取歧视性禁止限制或类似措施、符合实际情况需要。"])
    (fun inAviationTransportOrMfg discriminatoryMeasureAgainstPrc warrantedByCircumstances =>
      inAviationTransportOrMfg.and (discriminatoryMeasureAgainstPrc.and warrantedByCircumstances))

/-- 第261条全称充要刻画。 -/
theorem art261_reciprocal_countermeasures_iff (d m w : FactStatus) :
    (art261ReciprocalCountermeasures.expected d m w = .established ↔
      d = .established ∧ m = .established ∧ w = .established) ∧
    (art261ReciprocalCountermeasures.expected d m w = .negated ↔
      d = .negated ∨ m = .negated ∨ w = .negated) := by
  simp [art261ReciprocalCountermeasures, FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-- 第262条：本法自2026年7月1日起施行（精确公历日期比较，未重复声明 `@[legal_edition_family]`）。 -/
@[legal_model] def art262EffectiveDateRule : LegalModel (Ymd → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 262, "1"⟩, "本法自2026年7月1日起施行。"⟩
    "2025年修订版《民用航空法》自2026年7月1日（含当日）起正式施行，早于2026年7月1日的有效公历日期尚未施行，无效公历日期返回未决。"
    "本法尚未在全仓 `edition_events.json` 登记统一效力事件对象，故以精确 `Ymd` 序数判断独立刻画边界；不替代具体溯及力与过渡条款。"
    (externalFacts := ["待查询的精确公历日期 `Ymd`。"])
    (fun queryDate => onOrAfterDate ⟨2026, 7, 1⟩ queryDate)

/-- 第262条全称充要刻画与施行前后临界日见证（2026-06-30 否定、2026-07-01 成立、无效日期 2026-02-30 未决）。 -/
theorem art262_effective_date_iff (d : Ymd) :
    (art262EffectiveDateRule.expected d = .established ↔
      d.valid = true ∧ (⟨2026, 7, 1⟩ : Ymd).toOrdinal ≤ d.toOrdinal) ∧
    (art262EffectiveDateRule.expected d = .negated ↔
      d.valid = true ∧ d.toOrdinal < (⟨2026, 7, 1⟩ : Ymd).toOrdinal) := by
  have hv : (⟨2026, 7, 1⟩ : Ymd).valid = true := by decide
  simp [art262EffectiveDateRule, onOrAfterDate_eq_established_iff,
    onOrAfterDate_eq_negated_iff, hv]

/-- 第262条临界日三态校验：2026-06-30 未施行、2026-07-01 已施行、2026-02-30 非法日期保留未决。 -/
theorem art262_effective_date_boundary :
    art262EffectiveDateRule.expected ⟨2026, 6, 30⟩ = .negated ∧
    art262EffectiveDateRule.expected ⟨2026, 7, 1⟩ = .established ∧
    art262EffectiveDateRule.expected ⟨2026, 2, 30⟩ = .undetermined := by
  decide

end CnLaw.Semantics.Economic.CivilAviation.SupplementaryProvisions
