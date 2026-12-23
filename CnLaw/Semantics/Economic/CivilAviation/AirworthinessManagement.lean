import CnLaw.Semantics.Economic.CivilAviation.Part1Common

/-!
# 《中华人民共和国民用航空法》第二章第三节：民用航空器适航管理（第 25–35 条）

本模块基于 2025 年 12 月 27 日修订通过、2026 年 7 月 1 日施行的《中华人民共和国民用航空法》（`cn_05_024`），
对第二章第三节民用航空器适航管理全部 11 条（第 25–35 条）进行纯内核三态建模与全称双向性质证明：
- 第 25–27 条：设计保证系统与设计机构许可证书、四类产品/零部件型号合格/设计许可/型号认可/设计认可证书分流、设计大改（补充型号合格/改装设计批准/补充型号认可）与设计小改法定六特性界定及合格证明签发、设计转让受让人资质；
- 第 28–30 条：生产质量系统与生产机构许可证书、仅构成设计小改的零部件制造人许可证书（PMA）、维修机构许可证书；
- 第 31–33 条：中国籍适航证书与特许飞行证书、租用外国籍适航审查认可或取证、出口适航证书、民航化学产品与油料许可、所有人/承租人适航维持与持证维修；
- 第 34–35 条：民用无人驾驶航空器适航许可（含免予取得例外）与生产机构唯一产品识别码强制设置义务、国务院适航管理规定授权。
-/

namespace CnLaw.Semantics.Economic.CivilAviation.AirworthinessManagement

open CnLaw CnLaw.LawSource CnLaw.Organization
open CnLaw.Semantics.Economic.CivilAviation.Part1Common

/-! ## 第二十五条至第二十七条：设计机构、型号证书与设计更改 -/

/-- 第二十五条第一、二款：民用航空产品及零部件设计机构许可与受托技术检查资格。
返回（设计机构从业合规，可受委托提供技术检查等相关服务）。 -/
@[legal_model] def art25DesignOrganizationModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 25, "1"⟩
      "从事民用航空器及其发动机、螺旋桨（以下统称民用航空产品）和民用航空产品零部件设计、设计更改的机构，应当按照国务院民用航空主管部门的规定，建立相应的设计保证系统，并向国务院民用航空主管部门申请取得设计机构许可证书。")
    "从事民用航空产品及零部件设计或设计更改的机构须同时建立设计保证系统并取得设计机构许可证书；获证机构经委托可提供技术检查等相关服务。"
    "两项输出区分从业双要件合规与受托技术检查资格。"
    (fun engagedInDesignOrChange hasDesignAssuranceSystem holdsDesignOrgCertificate entrustedByCaac =>
      let compliance :=
        engagedInDesignOrChange.not.or (hasDesignAssuranceSystem.and holdsDesignOrgCertificate)
      let delegatedServiceEligible := holdsDesignOrgCertificate.and entrustedByCaac
      (compliance, delegatedServiceEligible))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 25, "2"⟩
        "取得设计机构许可证书的机构可以接受国务院民用航空主管部门的委托提供技术检查等相关服务。")
        "第二款：取得设计机构许可证书的机构可受托提供技术检查等相关服务。"])
    (externalFacts := ["是否从事民用航空产品或零部件设计/设计更改、是否建立设计保证系统、是否取得设计机构许可证书、是否接受国务院民航主管部门委托。"])

/-- 第二十五条：设计机构双要件与受托检查资格全称充要条件。 -/
theorem art25_design_organization_iff (eng das cert entr : FactStatus) :
    ((art25DesignOrganizationModel.expected eng das cert entr).1 = .established ↔
      eng = .negated ∨ (das = .established ∧ cert = .established)) ∧
    ((art25DesignOrganizationModel.expected eng das cert entr).1 = .negated ↔
      eng = .established ∧ (das = .negated ∨ cert = .negated)) ∧
    ((art25DesignOrganizationModel.expected eng das cert entr).2 = .established ↔
      cert = .established ∧ entr = .established) ∧
    ((art25DesignOrganizationModel.expected eng das cert entr).2 = .negated ↔
      cert = .negated ∨ entr = .negated) := by
  simp [art25DesignOrganizationModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第二十六条四款对应的四类设计/认可情形。 -/
@[legal_model, legal_non_action] inductive Art26DesignScenario where
  | domesticProductDesign
  | domesticPartDesign
  | foreignTcProductImportOrDomesticProd
  | foreignPartCertImportOrDomesticProd
  deriving DecidableEq, Repr

/-- 第二十六条：四类产品/零部件证书情形范围模型。 -/
@[legal_model] def art26ScenariosModel : LegalModel (List Art26DesignScenario) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 26, "1-4"⟩
      "设计民用航空产品，应当按照国务院民用航空主管部门的规定申请取得型号合格证书。\n\n设计民用航空产品零部件，应当按照国务院民用航空主管部门的规定申请取得设计许可证书。\n\n已取得外国颁发的型号合格证书的民用航空产品首次进口中国或者在中国境内生产的，应当按照国务院民用航空主管部门的规定申请取得型号认可证书。\n\n已取得外国颁发的设计许可证书的民用航空产品零部件首次进口中国或者在中国境内生产的，应当按照国务院民用航空主管部门的规定申请取得设计认可证书。")
    "按产品与零部件、国内设计与持外国证书首次进口或境内生产四个维度分流对应型号合格证书、设计许可证书、型号认可证书与设计认可证书。"
    "四款相互区分，不同情形须对应取得相应法定证书。"
    [.domesticProductDesign, .domesticPartDesign,
     .foreignTcProductImportOrDomesticProd, .foreignPartCertImportOrDomesticProd]

/-- 第二十六条四类情形词项映射。 -/
@[legal_model] def art26ScenariosMapping :
    LegalModel.EnumerationMapping art26ScenariosModel :=
  art26ScenariosModel.mapAtoms
    [("设计民用航空产品", .domesticProductDesign),
     ("设计民用航空产品零部件", .domesticPartDesign),
     ("已取得外国颁发的型号合格证书的民用航空产品首次进口中国或者在中国境内生产的", .foreignTcProductImportOrDomesticProd),
     ("已取得外国颁发的设计许可证书的民用航空产品零部件首次进口中国或者在中国境内生产的", .foreignPartCertImportOrDomesticProd)]

/-- 第二十六条第一至四款：四类法定证书对应持证合规判定。 -/
@[legal_model] def art26DesignCertificateModel :
    LegalModel (Art26DesignScenario → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 26, "1"⟩
      "设计民用航空产品，应当按照国务院民用航空主管部门的规定申请取得型号合格证书。")
    "依情形分别核验型号合格证书、设计许可证书、型号认可证书及设计认可证书，不得张冠李戴。"
    "单一输出精确路由至对应款项所要求的证书持有状态。"
    (fun scenario holdsTc holdsPartDesignCert holdsVtc holdsPartValidationCert =>
      match scenario with
      | .domesticProductDesign => holdsTc
      | .domesticPartDesign => holdsPartDesignCert
      | .foreignTcProductImportOrDomesticProd => holdsVtc
      | .foreignPartCertImportOrDomesticProd => holdsPartValidationCert)
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 26, "2"⟩
        "设计民用航空产品零部件，应当按照国务院民用航空主管部门的规定申请取得设计许可证书。")
        "第二款：设计零部件须取得设计许可证书。",
       .related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 26, "3"⟩
        "已取得外国颁发的型号合格证书的民用航空产品首次进口中国或者在中国境内生产的，应当按照国务院民用航空主管部门的规定申请取得型号认可证书。")
        "第三款：外国型号合格产品首次进口或境内生产须取得型号认可证书。",
       .related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 26, "4"⟩
        "已取得外国颁发的设计许可证书的民用航空产品零部件首次进口中国或者在中国境内生产的，应当按照国务院民用航空主管部门的规定申请取得设计认可证书。")
        "第四款：外国设计许可零部件首次进口或境内生产须取得设计认可证书。"])
    (externalFacts := ["设计或进口生产情形及相应型号合格、设计许可、型号认可、设计认可证书持有状态。"])

/-- 第二十六条：四类设计/认可证书精准路由全称充要条件。 -/
theorem art26_design_certificate_iff (s : Art26DesignScenario) (tc pd vtc pv : FactStatus) :
    (art26DesignCertificateModel.expected s tc pd vtc pv = .established ↔
      (s = .domesticProductDesign ∧ tc = .established) ∨
      (s = .domesticPartDesign ∧ pd = .established) ∨
      (s = .foreignTcProductImportOrDomesticProd ∧ vtc = .established) ∨
      (s = .foreignPartCertImportOrDomesticProd ∧ pv = .established)) ∧
    (art26DesignCertificateModel.expected s tc pd vtc pv = .negated ↔
      (s = .domesticProductDesign ∧ tc = .negated) ∨
      (s = .domesticPartDesign ∧ pd = .negated) ∨
      (s = .foreignTcProductImportOrDomesticProd ∧ vtc = .negated) ∨
      (s = .foreignPartCertImportOrDomesticProd ∧ pv = .negated)) := by
  cases s <;> simp [art26DesignCertificateModel, LegalModel.literal]

/-- 第二十七条第四款明列的判断“设计小改”是否具有显著影响的六项适航特性。 -/
@[legal_model, legal_non_action] inductive Art27AirworthinessCharacteristic where
  | weight
  | balance
  | structuralStrength
  | reliability
  | operationalCharacteristics
  | otherAirworthinessCharacteristics
  deriving DecidableEq, Repr

/-- 第二十七条第四款：设计小改六项特性范围模型。 -/
@[legal_model] def art27CharacteristicsModel : LegalModel (List Art27AirworthinessCharacteristic) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 27, "4"⟩
      "本法所称设计小改，是指对民用航空产品的重量、平衡、结构强度、可靠性、使用特性以及其他与民用航空产品适航性相关的特性没有显著影响的设计更改。")
    "列明判断设计小改须核验无显著影响的六项民用航空产品适航特性。"
    "任一项特性存在显著影响即不属于设计小改，须走大改审批通道。"
    [.weight, .balance, .structuralStrength, .reliability,
     .operationalCharacteristics, .otherAirworthinessCharacteristics]

/-- 第二十七条第四款六项特性词项映射。 -/
@[legal_model] def art27CharacteristicsMapping :
    LegalModel.EnumerationMapping art27CharacteristicsModel :=
  art27CharacteristicsModel.mapAtoms
    [("重量", .weight), ("平衡", .balance), ("结构强度", .structuralStrength),
     ("可靠性", .reliability), ("使用特性", .operationalCharacteristics),
     ("其他与民用航空产品适航性相关的特性", .otherAirworthinessCharacteristics)]

/-- 第二十七条：设计更改全条事实输入。 -/
@[legal_model] structure Art27DesignChangeFacts where
  significantEffectOn : Art27AirworthinessCharacteristic → FactStatus
  holdsDesignOrgCert : FactStatus
  holdsStcOrMda : FactStatus
  isForeignStcForPrcAircraft : FactStatus
  holdsVstc : FactStatus
  isOwnUnitMinorChange : FactStatus
  transferringLicensedDesign : FactStatus
  transfereeHoldsMatchingDesignOrgCert : FactStatus

/-- 第二十七条第一至五款：返回（构成设计小改，第一款国内更改合规，第二款外国 STC 在华实施合规，第三款签发小改合格证明适格，第五款设计转让合规）。 -/
@[legal_model] def art27DesignChangeModel :
    LegalModel (Art27DesignChangeFacts →
      FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 27, "1"⟩
      "对依照本法第二十六条第一款、第三款规定已取得相应证书的民用航空产品设计进行更改，应当由取得设计机构许可证书的机构进行，并按照国务院民用航空主管部门的规定申请取得补充型号合格证书或者改装设计批准证书；但是，相关更改属于设计小改的除外。")
    "设计小改要求对六项适航特性均无显著影响；非小改须由持证设计机构实施并取得 STC 或 MDA；外国 STC 拟在中国籍航空器实施须取 VSTC；持证设计机构可为本单位小改签发合格证明；转让许可设计/更改须受让人具备相应设计机构许可证书。"
    "五项输出完整覆盖第一至五款，严格保持三态未决传播。"
    (fun f =>
      let anySig := anyOf (art27CharacteristicsModel.expected.map f.significantEffectOn)
      let isMinorChange := anySig.not
      let domesticChangeOk :=
        isMinorChange.or (f.holdsDesignOrgCert.and f.holdsStcOrMda)
      let foreignStcOk := f.isForeignStcForPrcAircraft.not.or f.holdsVstc
      let minorCertIssueOk := f.holdsDesignOrgCert.and (isMinorChange.and f.isOwnUnitMinorChange)
      let transferOk :=
        f.transferringLicensedDesign.not.or f.transfereeHoldsMatchingDesignOrgCert
      (isMinorChange, domesticChangeOk, foreignStcOk, minorCertIssueOk, transferOk))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 27, "2"⟩
        "已取得外国颁发的补充型号合格证书的民用航空产品设计更改，拟在具有中华人民共和国国籍的民用航空器上实施的，应当向国务院民用航空主管部门申请取得补充型号认可证书。")
        "第二款：外国 STC 在中国籍航空器实施须取得补充型号认可证书。",
       .related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 27, "3"⟩
        "取得设计机构许可证书的机构可以为本单位进行的设计小改签发合格证明。")
        "第三款：持证设计机构可为本单位设计小改签发合格证明。",
       .related art27CharacteristicsModel.reading.source "第四款：设计小改的法定定义。",
       .related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 27, "5"⟩
        "转让经许可的设计或者设计更改的，受让人应当具备与拟转让的设计或者设计更改相适应的设计机构许可证书。")
        "第五款：转让经许可的设计或更改对受让人资质的要求。"])
    (externalFacts := ["对六项适航特性是否有显著影响、是否持设计机构许可证书、是否持 STC/MDA、是否外国 STC 拟在华实施及持 VSTC、是否本单位小改、是否转让及受让人是否具相应许可。"])

/-- 第二十七条：设计小改界定与五款规则全输出充要条件。 -/
theorem art27_design_change_iff (f : Art27DesignChangeFacts) :
    let r := art27DesignChangeModel.expected f
    let noSig :=
      f.significantEffectOn .weight = .negated ∧
      f.significantEffectOn .balance = .negated ∧
      f.significantEffectOn .structuralStrength = .negated ∧
      f.significantEffectOn .reliability = .negated ∧
      f.significantEffectOn .operationalCharacteristics = .negated ∧
      f.significantEffectOn .otherAirworthinessCharacteristics = .negated
    let someSig :=
      f.significantEffectOn .weight = .established ∨
      f.significantEffectOn .balance = .established ∨
      f.significantEffectOn .structuralStrength = .established ∨
      f.significantEffectOn .reliability = .established ∨
      f.significantEffectOn .operationalCharacteristics = .established ∨
      f.significantEffectOn .otherAirworthinessCharacteristics = .established
    (r.1 = .established ↔ noSig) ∧
    (r.1 = .negated ↔ someSig) ∧
    (r.2.1 = .established ↔ noSig ∨ (f.holdsDesignOrgCert = .established ∧ f.holdsStcOrMda = .established)) ∧
    (r.2.1 = .negated ↔ someSig ∧ (f.holdsDesignOrgCert = .negated ∨ f.holdsStcOrMda = .negated)) ∧
    (r.2.2.1 = .established ↔ f.isForeignStcForPrcAircraft = .negated ∨ f.holdsVstc = .established) ∧
    (r.2.2.1 = .negated ↔ f.isForeignStcForPrcAircraft = .established ∧ f.holdsVstc = .negated) ∧
    (r.2.2.2.1 = .established ↔
      f.holdsDesignOrgCert = .established ∧ noSig ∧ f.isOwnUnitMinorChange = .established) ∧
    (r.2.2.2.1 = .negated ↔
      f.holdsDesignOrgCert = .negated ∨ someSig ∨ f.isOwnUnitMinorChange = .negated) ∧
    (r.2.2.2.2 = .established ↔
      f.transferringLicensedDesign = .negated ∨ f.transfereeHoldsMatchingDesignOrgCert = .established) ∧
    (r.2.2.2.2 = .negated ↔
      f.transferringLicensedDesign = .established ∧ f.transfereeHoldsMatchingDesignOrgCert = .negated) := by
  simp [art27DesignChangeModel, art27CharacteristicsModel, LegalModel.literal, anyOf,
    and_est_iff, and_neg_iff, or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-! ## 第二十八条至第三十条：生产、零部件制造人（PMA）与维修许可 -/

/-- 第二十八条第一、二款：生产机构质量系统、许可证书、签发合格证明与受托检查。
返回（生产从业合规，可为本单位产品在许可范围内签发合格证明，可受托技术检查）。 -/
@[legal_model] def art28ProductionOrganizationModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 28, "1"⟩
      "从事民用航空产品和零部件生产的机构，应当按照国务院民用航空主管部门的规定建立生产质量系统，并申请取得生产机构许可证书。")
    "生产机构须建立生产质量系统并取得生产机构许可证书；获证机构可在许可范围内为本单位产品和零部件签发合格证明，并可接受委托提供技术检查等服务。"
    "三项输出分别锁定从业合规、合格证明签发边界与受托检查资格。"
    (fun engagedInProd hasQualitySystem holdsProdOrgCert withinLicenseScope ownUnitProduct entrustedByCaac =>
      (engagedInProd.not.or (hasQualitySystem.and holdsProdOrgCert),
       holdsProdOrgCert.and (withinLicenseScope.and ownUnitProduct),
       holdsProdOrgCert.and entrustedByCaac))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 28, "2"⟩
        "取得生产机构许可证书的机构可以在许可范围内为本单位生产的民用航空产品和零部件签发合格证明，并可以接受国务院民用航空主管部门的委托提供技术检查等相关服务。")
        "第二款：许可范围内签发本单位合格证明及受托技术检查。"])
    (externalFacts := ["是否从事产品零部件生产、是否建立生产质量系统、是否持生产机构许可证书、是否在许可范围内、是否本单位生产、是否接受民航主管部门委托。"])

/-- 第二十八条：生产机构合规、签发合格证明与受托服务三输出全称充要条件。 -/
theorem art28_production_organization_iff (eng qs cert scope own entr : FactStatus) :
    ((art28ProductionOrganizationModel.expected eng qs cert scope own entr).1 = .established ↔
      eng = .negated ∨ (qs = .established ∧ cert = .established)) ∧
    ((art28ProductionOrganizationModel.expected eng qs cert scope own entr).1 = .negated ↔
      eng = .established ∧ (qs = .negated ∨ cert = .negated)) ∧
    ((art28ProductionOrganizationModel.expected eng qs cert scope own entr).2.1 = .established ↔
      cert = .established ∧ scope = .established ∧ own = .established) ∧
    ((art28ProductionOrganizationModel.expected eng qs cert scope own entr).2.1 = .negated ↔
      cert = .negated ∨ scope = .negated ∨ own = .negated) ∧
    ((art28ProductionOrganizationModel.expected eng qs cert scope own entr).2.2 = .established ↔
      cert = .established ∧ entr = .established) ∧
    ((art28ProductionOrganizationModel.expected eng qs cert scope own entr).2.2 = .negated ↔
      cert = .negated ∨ entr = .negated) := by
  simp [art28ProductionOrganizationModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第二十九条：仅构成设计小改的零部件制造人许可证书（PMA）适用与合规判定。 -/
@[legal_model] def art29PmaCertificateModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 29, "1"⟩
      "仅设计和生产装于已获得型号合格证书或者型号认可证书的民用航空产品后只构成设计小改的民用航空产品零部件，按照国务院民用航空主管部门的规定无需取得设计机构许可证书和生产机构许可证书的，应当向国务院民用航空主管部门申请取得零部件制造人许可证书。")
    "同时满足装于已获 TC/VTC 产品、仅构成设计小改且按规定免予取得设计及生产机构许可证书的零部件制造人，应当申请取得零部件制造人许可证书。"
    "不落入该特殊通道的，回归第二十五、二十八条一般许可路径。"
    (fun installedOnCertifiedProduct onlyMinorChange exemptFromDoaAndPoa holdsPmaCert =>
      let triggersPma :=
        installedOnCertifiedProduct.and (onlyMinorChange.and exemptFromDoaAndPoa)
      triggersPma.not.or holdsPmaCert)
    (externalFacts := ["是否装于已获 TC 或 VTC 的产品、是否只构成设计小改、按规定是否无需设计/生产机构许可、是否已取得 PMA 许可证书。"])

/-- 第二十九条：零部件制造人许可证书全称充要条件。 -/
theorem art29_pma_certificate_iff (inst minor exemp pma : FactStatus) :
    (art29PmaCertificateModel.expected inst minor exemp pma = .established ↔
      (inst = .negated ∨ minor = .negated ∨ exemp = .negated) ∨ pma = .established) ∧
    (art29PmaCertificateModel.expected inst minor exemp pma = .negated ↔
      inst = .established ∧ minor = .established ∧ exemp = .established ∧ pma = .negated) := by
  simp [art29PmaCertificateModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff, and_assoc, or_assoc]

/-- 第三十条：民用航空产品和零部件维修机构许可合规判定。 -/
@[legal_model] def art30MaintenanceOrganizationModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 30, "1"⟩
      "从事民用航空产品和零部件维修的机构，应当按照国务院民用航空主管部门的规定申请取得维修机构许可证书。")
    "从事民用航空产品和零部件维修的机构须按规定申请取得维修机构许可证书并在规定范围内开展维修。"
    "非维修机构不触发本条。"
    (fun engagedInMaintenance compliesCaacRules holdsMaintenanceCert =>
      engagedInMaintenance.not.or (compliesCaacRules.and holdsMaintenanceCert))
    (externalFacts := ["是否从事产品或零部件维修、是否符合民航主管部门规定、是否取得维修机构许可证书。"])

/-- 第三十条：维修机构许可全称充要条件。 -/
theorem art30_maintenance_organization_iff (eng rules cert : FactStatus) :
    (art30MaintenanceOrganizationModel.expected eng rules cert = .established ↔
      eng = .negated ∨ (rules = .established ∧ cert = .established)) ∧
    (art30MaintenanceOrganizationModel.expected eng rules cert = .negated ↔
      eng = .established ∧ (rules = .negated ∨ cert = .negated)) := by
  simp [art30MaintenanceOrganizationModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-! ## 第三十一条至第三十五条：适航证书、特许飞行、油料化学许可、适航维持与无人机适航 -/

/-- 第三十一条输出：分别刻画中国籍飞行适航合规、租用外国籍规定飞行合规、
第 3 款出口适航证书申请资格（仅取决于是否出口民用航空器）以及基于该资格实际提出申请的状态。 -/
@[legal_model] structure Art31Outcome where
  prcFlightAirworthy : FactStatus
  foreignLeasedFlightAirworthy : FactStatus
  exportCertApplicationEligible : FactStatus
  exportCertApplicationSubmitted : FactStatus

/-- 第三十一条第一至三款：中国籍适航/特许飞行、租用外国籍适航认可或取证、出口适航证书申请资格与实际申请。 -/
@[legal_model] def art31AirworthinessCertificateModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus → FactStatus → Art31Outcome) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 31, "1"⟩
      "具有中华人民共和国国籍的民用航空器，应当按照国务院民用航空主管部门的规定申请取得适航证书，方可飞行。尚未取得适航证书，为生产试飞等目的需要进行飞行的，按照国务院民用航空主管部门的规定申请取得特许飞行证书后，可以在许可范围内从事飞行活动。")
    "中国籍民用航空器须持适航证书方可飞行，未取证但为生产试飞等目的可凭特许飞行证书在许可范围内飞行；租用外国籍航空器从事规定飞行须经原国籍适航证书审查认可或取得适航证书；出口民用航空器即依法具备申请取得出口适航证书的资格（与是否已提交申请分离）。"
    "特许飞行严格要求同时满足持特许飞行证书与在许可范围内飞行；第 3 款将‘可申请资格’与‘是否已实际提交申请’严格分离，未提交或提交状态待核均不减损出口方的申请资格。"
    (fun isPrcAircraft holdsAirworthinessCert holdsSpecialFlightPermit withinPermitScope
         isLeasedForeignForRegulatedFlight foreignCertValidated isExportingAircraft exportAppSubmitted =>
      let prcFlightOk :=
        isPrcAircraft.not.or
          (holdsAirworthinessCert.or (holdsSpecialFlightPermit.and withinPermitScope))
      let foreignLeasedOk :=
        isLeasedForeignForRegulatedFlight.not.or
          (foreignCertValidated.or holdsAirworthinessCert)
      { prcFlightAirworthy := prcFlightOk
        foreignLeasedFlightAirworthy := foreignLeasedOk
        exportCertApplicationEligible := isExportingAircraft
        exportCertApplicationSubmitted := isExportingAircraft.and exportAppSubmitted })
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 31, "2"⟩
        "租用具有外国国籍的民用航空器从事国务院民用航空主管部门规定的飞行活动，应当按照国务院民用航空主管部门的规定申请对原国籍登记国颁发的适航证书审查认可或者申请取得适航证书，方可飞行。")
        "第二款：租用外国籍航空器从事规定飞行活动的适航审查认可或取证要求。",
       .related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 31, "3"⟩
        "出口民用航空器，可以向国务院民用航空主管部门申请取得出口适航证书。")
        "第三款：出口民用航空器可申请出口适航证书。"])
    (externalFacts := ["是否中国籍航空器、是否持适航证书、是否持特许飞行证书、是否在特许许可范围内、是否租用外国籍从事规定飞行、原国籍适航证书是否获审查认可、是否出口民用航空器、是否已实际提交出口适航证书申请。"])

/-- 第三十一条：三类适航飞行、出口适航证书申请资格与实际申请四输出全称充要条件。 -/
theorem art31_airworthiness_certificate_iff (prc aw sp sc fl val exp req : FactStatus) :
    let r := art31AirworthinessCertificateModel.expected prc aw sp sc fl val exp req
    (r.prcFlightAirworthy = .established ↔
      prc = .negated ∨ aw = .established ∨ (sp = .established ∧ sc = .established)) ∧
    (r.prcFlightAirworthy = .negated ↔
      prc = .established ∧ aw = .negated ∧ (sp = .negated ∨ sc = .negated)) ∧
    (r.foreignLeasedFlightAirworthy = .established ↔
      fl = .negated ∨ val = .established ∨ aw = .established) ∧
    (r.foreignLeasedFlightAirworthy = .negated ↔
      fl = .established ∧ val = .negated ∧ aw = .negated) ∧
    (r.exportCertApplicationEligible = .established ↔ exp = .established) ∧
    (r.exportCertApplicationEligible = .negated ↔ exp = .negated) ∧
    (r.exportCertApplicationSubmitted = .established ↔ exp = .established ∧ req = .established) ∧
    (r.exportCertApplicationSubmitted = .negated ↔ exp = .negated ∨ req = .negated) := by
  simp [art31AirworthinessCertificateModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第三十一条第 3 款出口适航证书申请资格与提交行为无关性回归定理：
出口事实既定时，无论已提交、未提交还是提交情况待核，申请资格均保持成立且不受提交状态改变。 -/
theorem art31_export_eligibility_independent_of_submission :
    (∀ prc aw sp sc fl val exp req₁ req₂,
      (art31AirworthinessCertificateModel.expected prc aw sp sc fl val exp req₁).exportCertApplicationEligible =
      (art31AirworthinessCertificateModel.expected prc aw sp sc fl val exp req₂).exportCertApplicationEligible) ∧
    (let rSub := art31AirworthinessCertificateModel.expected
       .established .established .negated .negated .negated .negated .established .established
     let rUnsub := art31AirworthinessCertificateModel.expected
       .established .established .negated .negated .negated .negated .established .negated
     let rUnk := art31AirworthinessCertificateModel.expected
       .established .established .negated .negated .negated .negated .established .undetermined
     rSub.exportCertApplicationEligible = .established ∧
     rSub.exportCertApplicationSubmitted = .established ∧
     rUnsub.exportCertApplicationEligible = .established ∧
     rUnsub.exportCertApplicationSubmitted = .negated ∧
     rUnk.exportCertApplicationEligible = .established ∧
     rUnk.exportCertApplicationSubmitted = .undetermined) := by
  refine ⟨fun prc aw sp sc fl val exp req₁ req₂ => rfl, by decide⟩

/-- 第三十二条：民用航空化学产品设计生产及油料供应测试许可合规判定。 -/
@[legal_model] def art32AviationChemicalsAndFuelModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 32, "1"⟩
      "从事民用航空化学产品设计、生产和民用航空油料供应、测试的单位，应当按照国务院民用航空主管部门的规定申请取得相关许可证书。")
    "从事民用航空化学产品设计/生产或者民用航空油料供应/测试的单位，必须取得国务院民用航空主管部门相关许可证书。"
    "两类业务任一触发均须持相关许可证书。"
    (fun chemicalDesignOrProd fuelSupplyOrTest holdsRelevantPermit =>
      (chemicalDesignOrProd.or fuelSupplyOrTest).not.or holdsRelevantPermit)
    (externalFacts := ["是否从事民航化学产品设计生产、是否从事民航油料供应测试、是否取得相关许可证书。"])

/-- 第三十二条：民航化学产品与油料许可全称充要条件。 -/
theorem art32_aviation_chemicals_and_fuel_iff (chem fuel cert : FactStatus) :
    (art32AviationChemicalsAndFuelModel.expected chem fuel cert = .established ↔
      (chem = .negated ∧ fuel = .negated) ∨ cert = .established) ∧
    (art32AviationChemicalsAndFuelModel.expected chem fuel cert = .negated ↔
      (chem = .established ∨ fuel = .established) ∧ cert = .negated) := by
  simp [art32AviationChemicalsAndFuelModel, LegalModel.literal,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第三十三条：所有人或承租人按适航证书范围使用、维修保养及持证维修义务。 -/
@[legal_model] def art33ContinuingAirworthinessModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 33, "1"⟩
      "民用航空器的所有人或者承租人应当按照适航证书规定的使用范围使用民用航空器，做好民用航空器的维修保养工作，保证民用航空器处于适航状态；民用航空产品和零部件需要维修的，应当按照国务院民用航空主管部门的规定由取得相关许可的机构或者人员实施。")
    "所有人或承租人须在适航证书使用范围内使用、做好维修保养保证适航状态，且需要维修时须交由取得相关许可的机构或人员实施。"
    "无维修需求时不触发第四项持证维修子要件，但仍须持续满足前两项义务。"
    (fun withinCertOperatingScope maintainedAirworthy needsRepair repairedByLicensedEntityOrPerson =>
      let repairCompliance := needsRepair.not.or repairedByLicensedEntityOrPerson
      withinCertOperatingScope.and (maintainedAirworthy.and repairCompliance))
    (externalFacts := ["是否按适航证书使用范围使用、是否做好维修保养并处于适航状态、是否需要维修、是否由取得相关许可的机构或人员实施维修。"])

/-- 第三十三条：持续适航与持证维修全称充要条件。 -/
theorem art33_continuing_airworthiness_iff (scope maint need lic : FactStatus) :
    (art33ContinuingAirworthinessModel.expected scope maint need lic = .established ↔
      scope = .established ∧ maint = .established ∧ (need = .negated ∨ lic = .established)) ∧
    (art33ContinuingAirworthinessModel.expected scope maint need lic = .negated ↔
      scope = .negated ∨ maint = .negated ∨ (need = .established ∧ lic = .negated)) := by
  simp [art33ContinuingAirworthinessModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第三十四条第一款明列的民用无人驾驶航空器适航许可覆盖的五类活动。 -/
@[legal_model, legal_non_action] inductive Art34UavActivity where
  | design
  | production
  | importActivity
  | maintenance
  | flight
  deriving DecidableEq, Repr

/-- 第三十四条第一款：无人机五类活动范围模型。 -/
@[legal_model] def art34UavActivitiesModel : LegalModel (List Art34UavActivity) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 34, "1"⟩
      "从事民用无人驾驶航空器的设计、生产、进口、维修和飞行活动，应当按照国家有关规定向国务院民用航空主管部门申请取得适航许可，按照规定无需取得适航许可的除外。")
    "列明民用无人驾驶航空器适航许可管辖的设计、生产、进口、维修、飞行五类全生命周期活动。"
    "按国家有关规定无需取得适航许可的情形例外。"
    [.design, .production, .importActivity, .maintenance, .flight]

/-- 第三十四条第一款五类活动词项映射。 -/
@[legal_model] def art34UavActivitiesMapping :
    LegalModel.EnumerationMapping art34UavActivitiesModel :=
  art34UavActivitiesModel.mapAtoms
    [("设计", .design), ("生产", .production), ("进口", .importActivity),
     ("维修", .maintenance), ("飞行", .flight)]

/-- 第三十四条第一、二款：民用无人驾驶航空器适航许可与生产唯一产品识别码设置合规判定。
返回（第一款适航许可合规，第二款生产机构唯一产品识别码设置合规）。 -/
@[legal_model] def art34UavAirworthinessAndIdModel :
    LegalModel ((Art34UavActivity → FactStatus) → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 34, "1"⟩
      "从事民用无人驾驶航空器的设计、生产、进口、维修和飞行活动，应当按照国家有关规定向国务院民用航空主管部门申请取得适航许可，按照规定无需取得适航许可的除外。")
    "从事民用无人机设计、生产、进口、维修或飞行活动原则须取得适航许可（按规定免予取得的除外）；且生产机构必须为其生产的无人机设置唯一产品识别码。"
    "两项输出严格区分适航许可（有法定豁免）与生产唯一产品识别码（无豁免硬义务）。"
    (fun activity exemptFromAirworthinessPermit holdsUavAirworthinessPermit uniqueProductIdSet =>
      let anyActivity := anyOf (art34UavActivitiesModel.expected.map activity)
      let airworthinessOk :=
        anyActivity.not.or (exemptFromAirworthinessPermit.or holdsUavAirworthinessPermit)
      let uniqueIdOk := (activity .production).not.or uniqueProductIdSet
      (airworthinessOk, uniqueIdOk))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 34, "2"⟩
        "从事民用无人驾驶航空器生产的机构应当按照国家有关规定为其生产的无人驾驶航空器设置唯一产品识别码。")
        "第二款：民用无人机生产机构强制设置唯一产品识别码。"])
    (externalFacts := ["是否从事设计/生产/进口/维修/飞行活动、按规定是否免予取得适航许可、是否取得适航许可、是否设置唯一产品识别码。"])

/-- 第三十四条：无人机适航许可与唯一产品识别码双输出全称充要条件。 -/
theorem art34_uav_airworthiness_and_id_iff (act : Art34UavActivity → FactStatus)
    (exemp perm uid : FactStatus) :
    ((art34UavAirworthinessAndIdModel.expected act exemp perm uid).1 = .established ↔
      (act .design = .negated ∧ act .production = .negated ∧ act .importActivity = .negated ∧
       act .maintenance = .negated ∧ act .flight = .negated) ∨
      exemp = .established ∨ perm = .established) ∧
    ((art34UavAirworthinessAndIdModel.expected act exemp perm uid).1 = .negated ↔
      (act .design = .established ∨ act .production = .established ∨ act .importActivity = .established ∨
       act .maintenance = .established ∨ act .flight = .established) ∧
      exemp = .negated ∧ perm = .negated) ∧
    ((art34UavAirworthinessAndIdModel.expected act exemp perm uid).2 = .established ↔
      act .production = .negated ∨ uid = .established) ∧
    ((art34UavAirworthinessAndIdModel.expected act exemp perm uid).2 = .negated ↔
      act .production = .established ∧ uid = .negated) := by
  simp [art34UavAirworthinessAndIdModel, art34UavActivitiesModel, LegalModel.literal, anyOf,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第三十五条：国务院制定民用航空器适航管理规定的立法授权与合规判定。 -/
@[legal_model] def art35AirworthinessRegulationAuthorityModel :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 35, "1"⟩ "国务院根据本法制定民用航空器适航管理规定。")
    "民用航空器适航管理行政法规须由国务院根据本法制定。"
    "校验制定主体为国务院且以本法为上位法依据。"
    (fun enactedByStateCouncil groundedInThisLaw =>
      enactedByStateCouncil.and groundedInThisLaw)
    (externalFacts := ["规章制度是否由国务院制定、是否根据民用航空法制定。"])

/-- 第三十五条：国务院适航管理规定制定授权全称充要条件。 -/
theorem art35_airworthiness_regulation_authority_iff (sc law : FactStatus) :
    (art35AirworthinessRegulationAuthorityModel.expected sc law = .established ↔
      sc = .established ∧ law = .established) ∧
    (art35AirworthinessRegulationAuthorityModel.expected sc law = .negated ↔
      sc = .negated ∨ law = .negated) := by
  simp [art35AirworthinessRegulationAuthorityModel, LegalModel.literal, and_est_iff, and_neg_iff]

end CnLaw.Semantics.Economic.CivilAviation.AirworthinessManagement
