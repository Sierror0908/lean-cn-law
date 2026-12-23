import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国公司法》第194至217条：公司债券与公司财务、会计

本模块对《中华人民共和国公司法》（2023年12月29日第二次修订，2024年7月1日起施行，`cn_03_007`）
第九章（公司债券，第194至206条）与第十章（公司财务、会计，第207至217条）共 24 条条款建立纯内核三态语义模型与全称证明。

## 阅读导航与核心边界
1. **公司债券（第194至206条）**：公司债券定义与公开发行/非公开发行合规、公开发行证监会注册与募集办法十项必备、
   纸面债券载明与签名盖章、强制记名债券、债券持有人名册四项必备、登记结算机构四项制度、自由转让与背书记名过户、
   股份有限公司可转债（含董事会授权与上市公司注册）及债券持有人转换选择权、公开发行债券持有人会议决议效力、
   债券受托管理人聘请及勤勉忠实/利益冲突变更/违约赔偿。
2. **公司财务、会计（第207至217条）**：依法建立财会制度、年度财会报告编制与审计、有限责任公司送交与股份有限公司年会前20日
   置备/公开公司公告、税后利润分配与法定公积金10%提取及50%封顶/先弥亏/任意公积金/差异化分配/库存股不分红（精确整数分交叉相乘）、
   违法分红退还及损失赔偿、股东会分红决议起6个月精确公历分配期限（`Ymd.addMonthsClamped? 6`）、资本公积金三项来源、
   公积金用途与弥亏顺位（2023年新法允许先用任意与法定公积金后依法动用资本公积金）及法定公积金转增25%留存底线、
   会计师事务所聘用解聘与陈述意见权、提供真实完整会计资料、禁止另立账簿及个人名义开户存储公司资金。
-/

namespace CnLaw.Semantics.CivilCommercial.CompanyLawPart2.CorporateBondsAndFinance

open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.Interpretation CnLaw.TimePeriod

/-! ## 三值逻辑通用充要引理 -/

@[legal_auxiliary "三值逻辑合取否定充要条件，不涉及具体法律判断"]
private theorem fs_and_eq_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑析取成立充要条件，不涉及具体法律判断"]
private theorem fs_or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑否定成立与否定充要条件，不涉及具体法律判断"]
private theorem fs_not_iff (a : FactStatus) :
    (a.not = .established ↔ a = .negated) ∧ (a.not = .negated ↔ a = .established) := by
  cases a <;> decide

@[legal_auxiliary "三值逻辑列表全合取否定充要条件，不涉及具体法律判断"]
private theorem fs_all_eq_negated_iff : ∀ (xs : List FactStatus),
    FactStatus.all xs = .negated ↔ ∃ x ∈ xs, x = .negated
  | [] => by simp [FactStatus.all]
  | x :: xs => by
    simp only [FactStatus.all, fs_and_eq_negated_iff, List.mem_cons, exists_eq_or_imp,
      fs_all_eq_negated_iff]

@[legal_auxiliary "三值逻辑条件蕴含组合子，不涉及具体法律判断"]
private def fsImplies (cond req : FactStatus) : FactStatus :=
  cond.not.or req

@[legal_auxiliary "三值逻辑条件蕴含成立与否定充要条件，不涉及具体法律判断"]
private theorem fsImplies_iff (cond req : FactStatus) :
    (fsImplies cond req = .established ↔ cond = .negated ∨ req = .established) ∧
    (fsImplies cond req = .negated ↔ cond = .established ∧ req = .negated) := by
  cases cond <;> cases req <;> decide

@[legal_auxiliary "布尔转三值逻辑的成立与否定充要条件，不涉及具体法律判断"]
private theorem fs_ofBool_iff (b : Bool) :
    (FactStatus.ofBool b = .established ↔ b = true) ∧
    (FactStatus.ofBool b = .negated ↔ b = false) := by
  cases b <;> decide

/-! ## 第194条：公司债券定义、公开发行/非公开发行与证券法合规 -/

/-- 第194条公司债券定义与发行交易合规事实输入。 -/
@[legal_model] structure Art194CorporateBondFacts where
  issuedByCompanyWithPrincipalInterestRepayment : FactStatus
  isPublicOffering : FactStatus
  isPrivateOffering : FactStatus
  compliesWithSecuritiesLawAndAdminRegs : FactStatus
  deriving DecidableEq, Repr

/-- 第194条合规三态判定。 -/
@[legal_model] def art194BondCompliant (f : Art194CorporateBondFacts) : FactStatus :=
  FactStatus.all
    [f.issuedByCompanyWithPrincipalInterestRepayment,
     f.isPublicOffering.or f.isPrivateOffering,
     f.compliesWithSecuritiesLawAndAdminRegs]

@[legal_model] def art194Model : LegalModel (Art194CorporateBondFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 194, "1"⟩,
     "本法所称公司债券，是指公司发行的约定按期还本付息的有价证券。"⟩
    "公司债券是公司发行的约定按期还本付息的有价证券，可公开发行或非公开发行，其发行和交易须符合《证券法》等法律、行政法规的规定。"
    "2023年修订删除旧法“依照法定程序”限定语并明文确立公开发行与非公开发行双轨。"
    art194BondCompliant
    (supporting :=
      [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 194, "2"⟩,
        "公司债券可以公开发行，也可以非公开发行。"⟩ "第194条第2款。",
       .related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 194, "3"⟩,
        "公司债券的发行和交易应当符合《中华人民共和国证券法》等法律、行政法规的规定。"⟩ "第194条第3款。"])
    (externalFacts := ["是否约定按期还本付息、发行方式及证券法与行政法规合规状态。"])

theorem art194_corporate_bond_iff (f : Art194CorporateBondFacts) :
    (art194BondCompliant f = .established ↔
      f.issuedByCompanyWithPrincipalInterestRepayment = .established ∧
      (f.isPublicOffering = .established ∨ f.isPrivateOffering = .established) ∧
      f.compliesWithSecuritiesLawAndAdminRegs = .established) ∧
    (art194BondCompliant f = .negated ↔
      f.issuedByCompanyWithPrincipalInterestRepayment = .negated ∨
      (f.isPublicOffering = .negated ∧ f.isPrivateOffering = .negated) ∨
      f.compliesWithSecuritiesLawAndAdminRegs = .negated) := by
  unfold art194BondCompliant
  constructor
  · simp only [FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, fs_or_eq_established_iff]
  · simp only [fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, FactStatus.or_eq_negated_iff]

/-! ## 第195条：公开发行公司债券注册与募集办法必备事项 -/

/-- 第195条公开发行公司债券注册与募集办法事实输入。 -/
@[legal_model] structure Art195PublicBondFacts where
  isPublicBondOffering : FactStatus
  registeredWithCsrc : FactStatus
  offeringRulesPublished : FactStatus
  statesCompanyUseAmountFaceAndRate : FactStatus
  statesRepaymentGuaranteePriceAndDates : FactStatus
  statesNetAssetsUnmaturedTotalAndUnderwriter : FactStatus
  deriving DecidableEq, Repr

/-- 第195条合规三态判定。 -/
@[legal_model] def art195Compliant (f : Art195PublicBondFacts) : FactStatus :=
  fsImplies f.isPublicBondOffering
    (FactStatus.all
      [f.registeredWithCsrc,
       f.offeringRulesPublished,
       f.statesCompanyUseAmountFaceAndRate,
       f.statesRepaymentGuaranteePriceAndDates,
       f.statesNetAssetsUnmaturedTotalAndUnderwriter])

@[legal_model] def art195Model : LegalModel (Art195PublicBondFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 195, "1"⟩,
     "公开发行公司债券，应当经国务院证券监督管理机构注册，公告公司债券募集办法。"⟩
    "公开发行公司债券须经证监会注册并公告载明公司名称、资金用途、总额面额、利率、还本付息、担保、价格日期、净资产额、未到期债券总额及承销机构十项主要事项的募集办法。"
    "非公开发行公司债券不适用本条公开发行注册与公告义务。"
    art195Compliant
    (supporting :=
      [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 195, "2"⟩,
        "公司债券募集办法应当载明下列主要事项："⟩ "第195条第2款。"])
    (externalFacts := ["是否公开发行公司债券、证监会注册状态及募集办法十项法定内容完整性。"])

theorem art195_public_bond_iff (f : Art195PublicBondFacts) :
    (art195Compliant f = .established ↔
      f.isPublicBondOffering = .negated ∨
      (f.registeredWithCsrc = .established ∧
       f.offeringRulesPublished = .established ∧
       f.statesCompanyUseAmountFaceAndRate = .established ∧
       f.statesRepaymentGuaranteePriceAndDates = .established ∧
       f.statesNetAssetsUnmaturedTotalAndUnderwriter = .established)) ∧
    (art195Compliant f = .negated ↔
      f.isPublicBondOffering = .established ∧
      (f.registeredWithCsrc = .negated ∨
       f.offeringRulesPublished = .negated ∨
       f.statesCompanyUseAmountFaceAndRate = .negated ∨
       f.statesRepaymentGuaranteePriceAndDates = .negated ∨
       f.statesNetAssetsUnmaturedTotalAndUnderwriter = .negated)) := by
  unfold art195Compliant
  constructor
  · rw [(fsImplies_iff _ _).1]
    simp only [FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
  · rw [(fsImplies_iff _ _).2]
    simp only [fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left]

/-! ## 第196条：纸面形式公司债券载明事项、签名与盖章 -/

/-- 第196条纸面债券事实输入。 -/
@[legal_model] structure Art196PaperBondFacts where
  isPaperFormBond : FactStatus
  statesCompanyNameFaceValueRateMaturity : FactStatus
  signedByLegalRepresentative : FactStatus
  sealedByCompany : FactStatus
  deriving DecidableEq, Repr

/-- 第196条合规三态判定。 -/
@[legal_model] def art196PaperBondCompliant (f : Art196PaperBondFacts) : FactStatus :=
  fsImplies f.isPaperFormBond
    (FactStatus.all
      [f.statesCompanyNameFaceValueRateMaturity,
       f.signedByLegalRepresentative,
       f.sealedByCompany])

@[legal_model] def art196Model : LegalModel (Art196PaperBondFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 196, "1"⟩,
     "公司以纸面形式发行公司债券的，应当在债券上载明公司名称、债券票面金额、利率、偿还期限等事项，并由法定代表人签名，公司盖章。"⟩
    "纸面形式公司债券须载明公司名称、票面金额、利率、偿还期限等事项，并经法定代表人签名及公司盖章。"
    "电子薄记式公司债券适用登记结算机构规则。"
    art196PaperBondCompliant
    (externalFacts := ["债券载体是否为纸面形式、载明要素、法定代表人签名与公司盖章。"])

theorem art196_paper_bond_iff (f : Art196PaperBondFacts) :
    (art196PaperBondCompliant f = .established ↔
      f.isPaperFormBond = .negated ∨
      (f.statesCompanyNameFaceValueRateMaturity = .established ∧
       f.signedByLegalRepresentative = .established ∧
       f.sealedByCompany = .established)) ∧
    (art196PaperBondCompliant f = .negated ↔
      f.isPaperFormBond = .established ∧
      (f.statesCompanyNameFaceValueRateMaturity = .negated ∨
       f.signedByLegalRepresentative = .negated ∨
       f.sealedByCompany = .negated)) := by
  unfold art196PaperBondCompliant
  constructor
  · rw [(fsImplies_iff _ _).1]
    simp only [FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
  · rw [(fsImplies_iff _ _).2]
    simp only [fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left]

/-! ## 第197条：公司债券强制记名 -/

/-- 第197条公司债券记名要件事实输入。 -/
@[legal_model] structure Art197RegisteredBondFacts where
  isCorporateBond : FactStatus
  isRegisteredBond : FactStatus
  deriving DecidableEq, Repr

/-- 第197条合规三态判定（2023年修订全面取消无记名公司债券）。 -/
@[legal_model] def art197Compliant (f : Art197RegisteredBondFacts) : FactStatus :=
  fsImplies f.isCorporateBond f.isRegisteredBond

@[legal_model] def art197Model : LegalModel (Art197RegisteredBondFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 197, "1"⟩,
     "公司债券应当为记名债券。"⟩
    "全部公司债券均应当为记名债券，不再允许发行无记名公司债券。"
    "与第147条第2款强制记名股票保持制度对称。"
    art197Compliant
    (externalFacts := ["是否属公司债券及是否为记名债券。"])

theorem art197_registered_bond_iff (f : Art197RegisteredBondFacts) :
    (art197Compliant f = .established ↔
      f.isCorporateBond = .negated ∨ f.isRegisteredBond = .established) ∧
    (art197Compliant f = .negated ↔
      f.isCorporateBond = .established ∧ f.isRegisteredBond = .negated) := by
  unfold art197Compliant
  exact fsImplies_iff _ _

/-! ## 第198条：公司债券持有人名册置备与四项必备事项 -/

/-- 第198条债券持有人名册事实输入。 -/
@[legal_model] structure Art198BondRegisterFacts where
  issuedCorporateBonds : FactStatus
  maintainsBondholderRegister : FactStatus
  recordsHolderNameAndDomicile : FactStatus
  recordsAcquisitionDateAndSerialNo : FactStatus
  recordsTotalFaceRateAndRepaymentTerms : FactStatus
  recordsIssuanceDate : FactStatus
  deriving DecidableEq, Repr

/-- 第198条合规三态判定。 -/
@[legal_model] def art198RegisterCompliant (f : Art198BondRegisterFacts) : FactStatus :=
  fsImplies f.issuedCorporateBonds
    (FactStatus.all
      [f.maintainsBondholderRegister,
       f.recordsHolderNameAndDomicile,
       f.recordsAcquisitionDateAndSerialNo,
       f.recordsTotalFaceRateAndRepaymentTerms,
       f.recordsIssuanceDate])

@[legal_model] def art198Model : LegalModel (Art198BondRegisterFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 198, "1"⟩,
     "公司发行公司债券应当置备公司债券持有人名册。"⟩
    "发行公司债券须置备债券持有人名册，并完整载明持有人姓名名称住所、取得日期与编号、总额面额利率与还本付息方式、发行日期四项法定事项。"
    "证券登记结算机构集中登记托管的名册视为满足置备义务的具体认定由证券监管规则细化。"
    art198RegisterCompliant
    (supporting :=
      [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 198, "2"⟩,
        "发行公司债券的，应当在公司债券持有人名册上载明下列事项："⟩ "第198条第2款。"])
    (externalFacts := ["是否发行公司债券及债券持有人名册置备与四项载明情况。"])

theorem art198_bond_register_iff (f : Art198BondRegisterFacts) :
    (art198RegisterCompliant f = .established ↔
      f.issuedCorporateBonds = .negated ∨
      (f.maintainsBondholderRegister = .established ∧
       f.recordsHolderNameAndDomicile = .established ∧
       f.recordsAcquisitionDateAndSerialNo = .established ∧
       f.recordsTotalFaceRateAndRepaymentTerms = .established ∧
       f.recordsIssuanceDate = .established)) ∧
    (art198RegisterCompliant f = .negated ↔
      f.issuedCorporateBonds = .established ∧
      (f.maintainsBondholderRegister = .negated ∨
       f.recordsHolderNameAndDomicile = .negated ∨
       f.recordsAcquisitionDateAndSerialNo = .negated ∨
       f.recordsTotalFaceRateAndRepaymentTerms = .negated ∨
       f.recordsIssuanceDate = .negated)) := by
  unfold art198RegisterCompliant
  constructor
  · rw [(fsImplies_iff _ _).1]
    simp only [FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
  · rw [(fsImplies_iff _ _).2]
    simp only [fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left]

/-! ## 第199条：公司债券登记结算机构四项制度 -/

/-- 第199条登记结算机构制度事实输入。 -/
@[legal_model] structure Art199DepositorySystemFacts where
  isBondDepositoryAndClearingInst : FactStatus
  hasRegistrationAndCustodySystems : FactStatus
  hasInterestPaymentAndRedemptionSystems : FactStatus
  deriving DecidableEq, Repr

/-- 第199条合规三态判定。 -/
@[legal_model] def art199Compliant (f : Art199DepositorySystemFacts) : FactStatus :=
  fsImplies f.isBondDepositoryAndClearingInst
    (f.hasRegistrationAndCustodySystems.and f.hasInterestPaymentAndRedemptionSystems)

@[legal_model] def art199Model : LegalModel (Art199DepositorySystemFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 199, "1"⟩,
     "公司债券的登记结算机构应当建立债券登记、存管、付息、兑付等相关制度。"⟩
    "公司债券登记结算机构须建立债券登记、存管、付息、兑付等相关业务制度。"
    "具体结算业务细则由证券登记结算机构制定并受证监会监管。"
    art199Compliant
    (externalFacts := ["是否属债券登记结算机构及四项制度建设情况。"])

theorem art199_depository_system_iff (f : Art199DepositorySystemFacts) :
    (art199Compliant f = .established ↔
      f.isBondDepositoryAndClearingInst = .negated ∨
      (f.hasRegistrationAndCustodySystems = .established ∧
       f.hasInterestPaymentAndRedemptionSystems = .established)) ∧
    (art199Compliant f = .negated ↔
      f.isBondDepositoryAndClearingInst = .established ∧
      (f.hasRegistrationAndCustodySystems = .negated ∨
       f.hasInterestPaymentAndRedemptionSystems = .negated)) := by
  unfold art199Compliant
  constructor
  · rw [(fsImplies_iff _ _).1, FactStatus.and_eq_established_iff]
  · rw [(fsImplies_iff _ _).2, fs_and_eq_negated_iff]

/-! ## 第200条：公司债券转让与协议定价 -/

/-- 第200条公司债券转让事实输入。 -/
@[legal_model] structure Art200BondTransferFacts where
  transferPriceAgreedByParties : FactStatus
  compliesWithLawsAndAdminRegs : FactStatus
  deriving DecidableEq, Repr

/-- 第200条合规三态判定。 -/
@[legal_model] def art200TransferLawful (f : Art200BondTransferFacts) : FactStatus :=
  f.transferPriceAgreedByParties.and f.compliesWithLawsAndAdminRegs

@[legal_model] def art200Model : LegalModel (Art200BondTransferFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 200, "1"⟩,
     "公司债券可以转让，转让价格由转让人与受让人约定。"⟩
    "公司债券可依法转让，转让价格由当事人约定且转让须符合法律、行政法规的规定。"
    "2023年修订删除旧法限定于证券交易所转让的要求，以第2款合法合规条款统摄。"
    art200TransferLawful
    (supporting :=
      [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 200, "2"⟩,
        "公司债券的转让应当符合法律、行政法规的规定。"⟩ "第200条第2款。"])
    (externalFacts := ["转让价格约定与法律行政法规符合情况。"])

theorem art200_bond_transfer_iff (f : Art200BondTransferFacts) :
    (art200TransferLawful f = .established ↔
      f.transferPriceAgreedByParties = .established ∧
      f.compliesWithLawsAndAdminRegs = .established) ∧
    (art200TransferLawful f = .negated ↔
      f.transferPriceAgreedByParties = .negated ∨
      f.compliesWithLawsAndAdminRegs = .negated) := by
  unfold art200TransferLawful
  exact ⟨FactStatus.and_eq_established_iff _ _, fs_and_eq_negated_iff _ _⟩

/-! ## 第201条：公司债券背书转让与名册过户记载 -/

/-- 第201条债券背书转让与名册记载事实输入。 -/
@[legal_model] structure Art201BondEndorsementFacts where
  transferredByEndorsementOrStatutoryWay : FactStatus
  transfereeRecordedInBondRegister : FactStatus
  deriving DecidableEq, Repr

/-- 第201条合规三态判定。 -/
@[legal_model] def art201EndorsementCompliant (f : Art201BondEndorsementFacts) : FactStatus :=
  f.transferredByEndorsementOrStatutoryWay.and f.transfereeRecordedInBondRegister

@[legal_model] def art201Model : LegalModel (Art201BondEndorsementFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 201, "1"⟩,
     "公司债券由债券持有人以背书方式或者法律、行政法规规定的其他方式转让；转让后由公司将受让人的姓名或者名称及住所记载于公司债券持有人名册。"⟩
    "公司债券须以背书或法律、行政法规规定的其他方式转让，转让后公司须将受让人姓名或名称及住所记载于债券持有人名册。"
    "与第159条第1款记名股票转让过户规则保持对称。"
    art201EndorsementCompliant
    (externalFacts := ["转让方式与债券持有人名册变更记载情况。"])

theorem art201_bond_endorsement_iff (f : Art201BondEndorsementFacts) :
    (art201EndorsementCompliant f = .established ↔
      f.transferredByEndorsementOrStatutoryWay = .established ∧
      f.transfereeRecordedInBondRegister = .established) ∧
    (art201EndorsementCompliant f = .negated ↔
      f.transferredByEndorsementOrStatutoryWay = .negated ∨
      f.transfereeRecordedInBondRegister = .negated) := by
  unfold art201EndorsementCompliant
  exact ⟨FactStatus.and_eq_established_iff _ _, fs_and_eq_negated_iff _ _⟩

/-! ## 第202条：股份有限公司可转换公司债券发行、注册与标明 -/

/-- 第202条可转换公司债券发行事实输入。 -/
@[legal_model] structure Art202ConvertibleBondFacts where
  isJointStockCompany : FactStatus
  approvedByShareholderMeeting : FactStatus
  approvedByAuthorizedBoard : FactStatus
  conversionRulesSpecified : FactStatus
  isListedCompany : FactStatus
  registeredWithCsrc : FactStatus
  markedOnBondAndRecordedInRegister : FactStatus
  deriving DecidableEq, Repr

/-- 第202条可转债发行合规三态判定（2023年修订扩展至全部股份有限公司并允许授权董事会决议，上市公司仍须经证监会注册）。 -/
@[legal_model] def art202ConvertibleBondCompliant (f : Art202ConvertibleBondFacts) : FactStatus :=
  FactStatus.all
    [f.isJointStockCompany,
     f.approvedByShareholderMeeting.or f.approvedByAuthorizedBoard,
     f.conversionRulesSpecified,
     fsImplies f.isListedCompany f.registeredWithCsrc,
     f.markedOnBondAndRecordedInRegister]

@[legal_model] def art202Model : LegalModel (Art202ConvertibleBondFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 202, "1"⟩,
     "股份有限公司经股东会决议，或者经公司章程、股东会授权由董事会决议，可以发行可转换为股票的公司债券，并规定具体的转换办法。上市公司发行可转换为股票的公司债券，应当经国务院证券监督管理机构注册。"⟩
    "股份有限公司（不限于上市公司）可经股东会或授权董事会决议发行可转债并规定具体转换办法；上市公司发行须经证监会注册；且须在债券标明可转换公司债券字样并在名册载明数额。"
    "有限责任公司不具备本条发行可转换公司债券的主体资格。"
    art202ConvertibleBondCompliant
    (supporting :=
      [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 202, "2"⟩,
        "发行可转换为股票的公司债券，应当在债券上标明可转换公司债券字样，并在公司债券持有人名册上载明可转换公司债券的数额。"⟩
        "第202条第2款规定可转债字样标明与名册数额记载。"])
    (externalFacts := ["公司类型、决议与授权状态、转换办法、是否上市公司及证监会注册、债券标明及名册记载。"])

theorem art202_convertible_bond_iff (f : Art202ConvertibleBondFacts) :
    (art202ConvertibleBondCompliant f = .established ↔
      f.isJointStockCompany = .established ∧
      (f.approvedByShareholderMeeting = .established ∨ f.approvedByAuthorizedBoard = .established) ∧
      f.conversionRulesSpecified = .established ∧
      (f.isListedCompany = .negated ∨ f.registeredWithCsrc = .established) ∧
      f.markedOnBondAndRecordedInRegister = .established) ∧
    (art202ConvertibleBondCompliant f = .negated ↔
      f.isJointStockCompany = .negated ∨
      (f.approvedByShareholderMeeting = .negated ∧ f.approvedByAuthorizedBoard = .negated) ∨
      f.conversionRulesSpecified = .negated ∨
      (f.isListedCompany = .established ∧ f.registeredWithCsrc = .negated) ∨
      f.markedOnBondAndRecordedInRegister = .negated) := by
  unfold art202ConvertibleBondCompliant
  constructor
  · simp only [FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, fs_or_eq_established_iff, (fsImplies_iff _ _).1]
  · simp only [fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, FactStatus.or_eq_negated_iff, (fsImplies_iff _ _).2]

/-! ## 第203条：可转换公司债券持有人转换选择权与法定例外 -/

/-- 第203条可转债转换选择权事实输入。 -/
@[legal_model] structure Art203ConversionOptionFacts where
  isConvertibleBond : FactStatus
  holderElectsToConvert : FactStatus
  companyExchangesPerRules : FactStatus
  lawOrAdminRegProvidesOtherwise : FactStatus
  deriving DecidableEq, Repr

/-- 第203条换发股票义务与尊重持有人选择权综合结果。 -/
@[legal_model] structure Art203Outcome where
  holderHasChoiceRight : FactStatus
  companyMustExchangeStock : FactStatus
  exchangeFulfilled : FactStatus
  deriving DecidableEq, Repr

/-- 第203条三态评估。 -/
@[legal_model] def art203Evaluate (f : Art203ConversionOptionFacts) : Art203Outcome :=
  let hasChoice := f.isConvertibleBond.and f.lawOrAdminRegProvidesOtherwise.not
  let mustExchange := hasChoice.and f.holderElectsToConvert
  { holderHasChoiceRight := hasChoice
    companyMustExchangeStock := mustExchange
    exchangeFulfilled := fsImplies mustExchange f.companyExchangesPerRules }

@[legal_model] def art203Model : LegalModel (Art203ConversionOptionFacts → Art203Outcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 203, "1"⟩,
     "发行可转换为股票的公司债券的，公司应当按照其转换办法向债券持有人换发股票，但债券持有人对转换股票或者不转换股票有选择权。法律、行政法规另有规定的除外。"⟩
    "可转债持有人原则上享有转股或不转股的选择权（法律、行政法规另有规定除外），选择转股时公司须按转换办法换发股票。"
    "2023年修订增设“法律、行政法规另有规定的除外”为强制转股工具留出法定接口。"
    art203Evaluate
    (externalFacts := ["是否可转债、持有人转股选择、公司换发履行情况及是否存在强制转股法定例外。"])

theorem art203_conversion_option_full_iff (f : Art203ConversionOptionFacts) :
    ((art203Evaluate f).holderHasChoiceRight = .established ↔
      f.isConvertibleBond = .established ∧ f.lawOrAdminRegProvidesOtherwise = .negated) ∧
    ((art203Evaluate f).holderHasChoiceRight = .negated ↔
      f.isConvertibleBond = .negated ∨ f.lawOrAdminRegProvidesOtherwise = .established) ∧
    ((art203Evaluate f).companyMustExchangeStock = .established ↔
      (art203Evaluate f).holderHasChoiceRight = .established ∧ f.holderElectsToConvert = .established) ∧
    ((art203Evaluate f).companyMustExchangeStock = .negated ↔
      (art203Evaluate f).holderHasChoiceRight = .negated ∨ f.holderElectsToConvert = .negated) ∧
    ((art203Evaluate f).exchangeFulfilled = .established ↔
      (art203Evaluate f).companyMustExchangeStock = .negated ∨ f.companyExchangesPerRules = .established) ∧
    ((art203Evaluate f).exchangeFulfilled = .negated ↔
      (art203Evaluate f).companyMustExchangeStock = .established ∧ f.companyExchangesPerRules = .negated) := by
  unfold art203Evaluate
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [FactStatus.and_eq_established_iff, (fs_not_iff _).1]
  · rw [fs_and_eq_negated_iff, (fs_not_iff _).2]
  · exact FactStatus.and_eq_established_iff _ _
  · exact fs_and_eq_negated_iff _ _
  · exact (fsImplies_iff _ _).1
  · exact (fsImplies_iff _ _).2

/-! ## 第204条：公开发行公司债券持有人会议及对同期全体持有人效力（2023年新增） -/

/-- 第204条债券持有人会议设立与决议效力事实输入。 -/
@[legal_model] structure Art204BondholderMeetingFacts where
  isPublicBondOffering : FactStatus
  meetingEstablishedForSameTranche : FactStatus
  rulesSpecifiedInProspectus : FactStatus
  resolutionAdoptedOnRelevantMatter : FactStatus
  prospectusProvidesOtherwiseOnBindingEffect : FactStatus
  deriving DecidableEq, Repr

/-- 第204条设立合规与决议拘束力结果。 -/
@[legal_model] structure Art204Outcome where
  setupCompliant : FactStatus
  resolutionBindsAllSameTrancheHolders : FactStatus
  deriving DecidableEq, Repr

/-- 第204条三态评估。 -/
@[legal_model] def art204Evaluate (f : Art204BondholderMeetingFacts) : Art204Outcome :=
  { setupCompliant :=
      fsImplies f.isPublicBondOffering
        (f.meetingEstablishedForSameTranche.and f.rulesSpecifiedInProspectus)
    resolutionBindsAllSameTrancheHolders :=
      FactStatus.all
        [f.resolutionAdoptedOnRelevantMatter,
         f.prospectusProvidesOtherwiseOnBindingEffect.not] }

@[legal_model] def art204Model : LegalModel (Art204BondholderMeetingFacts → Art204Outcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 204, "1"⟩,
     "公开发行公司债券的，应当为同期债券持有人设立债券持有人会议，并在债券募集办法中对债券持有人会议的召集程序、会议规则和其他重要事项作出规定。债券持有人会议可以对与债券持有人有利害关系的事项作出决议。"⟩
    "公开发行公司债券须为同期持有人设立债券持有人会议并在募集办法中规定程序规则；除募集办法另有约定外，持有人会议决议对同期全体债券持有人发生效力。"
    "对非公开发行公司债券是否设立持有人会议留由当事人约定。"
    art204Evaluate
    (supporting :=
      [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 204, "2"⟩,
        "除公司债券募集办法另有约定外，债券持有人会议决议对同期全体债券持有人发生效力。"⟩
        "第204条第2款规定债券持有人会议决议对同期全体持有人的拘束力及约定例外。"])
    (externalFacts := ["是否公开发行、持有人会议设立与规则载明、决议作出及募集办法特别约定。"])

theorem art204_bondholder_meeting_full_iff (f : Art204BondholderMeetingFacts) :
    ((art204Evaluate f).setupCompliant = .established ↔
      f.isPublicBondOffering = .negated ∨
      (f.meetingEstablishedForSameTranche = .established ∧ f.rulesSpecifiedInProspectus = .established)) ∧
    ((art204Evaluate f).setupCompliant = .negated ↔
      f.isPublicBondOffering = .established ∧
      (f.meetingEstablishedForSameTranche = .negated ∨ f.rulesSpecifiedInProspectus = .negated)) ∧
    ((art204Evaluate f).resolutionBindsAllSameTrancheHolders = .established ↔
      f.resolutionAdoptedOnRelevantMatter = .established ∧
      f.prospectusProvidesOtherwiseOnBindingEffect = .negated) ∧
    ((art204Evaluate f).resolutionBindsAllSameTrancheHolders = .negated ↔
      f.resolutionAdoptedOnRelevantMatter = .negated ∨
      f.prospectusProvidesOtherwiseOnBindingEffect = .established) := by
  unfold art204Evaluate
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(fsImplies_iff _ _).1, FactStatus.and_eq_established_iff]
  · rw [(fsImplies_iff _ _).2, fs_and_eq_negated_iff]
  · simp only [FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, (fs_not_iff _).1]
  · simp only [fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, (fs_not_iff _).2]

/-! ## 第205条：公开发行公司债券受托管理人聘请与法定职权（2023年新增） -/

/-- 第205条债券受托管理人事实输入。 -/
@[legal_model] structure Art205BondTrusteeFacts where
  isPublicBondOffering : FactStatus
  issuerEngagedBondTrustee : FactStatus
  authorizedForRepaymentPreservationSuitBankruptcy : FactStatus
  deriving DecidableEq, Repr

/-- 第205条合规三态判定。 -/
@[legal_model] def art205Compliant (f : Art205BondTrusteeFacts) : FactStatus :=
  fsImplies f.isPublicBondOffering
    (f.issuerEngagedBondTrustee.and f.authorizedForRepaymentPreservationSuitBankruptcy)

@[legal_model] def art205Model : LegalModel (Art205BondTrusteeFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 205, "1"⟩,
     "公开发行公司债券的，发行人应当为债券持有人聘请债券受托管理人，由其为债券持有人办理受领清偿、债权保全、与债券相关的诉讼以及参与债务人破产程序等事项。"⟩
    "公开发行公司债券的发行人必须聘请债券受托管理人，并赋予其受领清偿、债权保全、债券诉讼及参与破产程序等法定代表权能。"
    "受托管理人资格门槛由《证券法》及证监会规定。"
    art205Compliant
    (externalFacts := ["是否公开发行公司债券、受托管理人聘请及权能配置情况。"])

theorem art205_bond_trustee_iff (f : Art205BondTrusteeFacts) :
    (art205Compliant f = .established ↔
      f.isPublicBondOffering = .negated ∨
      (f.issuerEngagedBondTrustee = .established ∧
       f.authorizedForRepaymentPreservationSuitBankruptcy = .established)) ∧
    (art205Compliant f = .negated ↔
      f.isPublicBondOffering = .established ∧
      (f.issuerEngagedBondTrustee = .negated ∨
       f.authorizedForRepaymentPreservationSuitBankruptcy = .negated)) := by
  unfold art205Compliant
  constructor
  · rw [(fsImplies_iff _ _).1, FactStatus.and_eq_established_iff]
  · rw [(fsImplies_iff _ _).2, fs_and_eq_negated_iff]

/-! ## 第206条：债券受托管理人勤勉义务、利益冲突变更与赔偿责任（2023年新增） -/

/-- 第206条债券受托管理人履职与责任事实输入。 -/
@[legal_model] structure Art206TrusteeDutyFacts where
  diligentAndImpartialNoHarm : FactStatus
  conflictOfInterestMayHarmHolders : FactStatus
  violatedLawAdminRegOrMeetingResolution : FactStatus
  harmedBondholdersInterests : FactStatus
  deriving DecidableEq, Repr

/-- 第206条履职合规、可决议变更与赔偿责任结果。 -/
@[legal_model] structure Art206Outcome where
  dutyCompliant : FactStatus
  meetingMayReplaceTrustee : FactStatus
  trusteeLiableForDamages : FactStatus
  deriving DecidableEq, Repr

/-- 第206条三态评估。 -/
@[legal_model] def art206Evaluate (f : Art206TrusteeDutyFacts) : Art206Outcome :=
  { dutyCompliant := f.diligentAndImpartialNoHarm
    meetingMayReplaceTrustee := f.conflictOfInterestMayHarmHolders
    trusteeLiableForDamages :=
      f.violatedLawAdminRegOrMeetingResolution.and f.harmedBondholdersInterests }

@[legal_model] def art206Model : LegalModel (Art206TrusteeDutyFacts → Art206Outcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 206, "1"⟩,
     "债券受托管理人应当勤勉尽责，公正履行受托管理职责，不得损害债券持有人利益。"⟩
    "债券受托管理人负勤勉公正义务；存在可能损害持有人利益的利益冲突时持有人会议可决议变更受托管理人；违反法律、行政法规或持有人会议决议损害持有人利益的须承担赔偿责任。"
    "违约赔偿范围及举证责任由司法实务结合受托管理协议核定。"
    art206Evaluate
    (supporting :=
      [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 206, "2"⟩,
        "受托管理人与债券持有人存在利益冲突可能损害债券持有人利益的，债券持有人会议可以决议变更债券受托管理人。"⟩ "第206条第2款。",
       .related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 206, "3"⟩,
        "债券受托管理人违反法律、行政法规或者债券持有人会议决议，损害债券持有人利益的，应当承担赔偿责任。"⟩ "第206条第3款。"])
    (externalFacts := ["受托管理人勤勉履职状态、利益冲突风险、违法违决议行为及持有人损失。"])

theorem art206_trustee_duty_full_iff (f : Art206TrusteeDutyFacts) :
    (art206Evaluate f).dutyCompliant = f.diligentAndImpartialNoHarm ∧
    (art206Evaluate f).meetingMayReplaceTrustee = f.conflictOfInterestMayHarmHolders ∧
    ((art206Evaluate f).trusteeLiableForDamages = .established ↔
      f.violatedLawAdminRegOrMeetingResolution = .established ∧
      f.harmedBondholdersInterests = .established) ∧
    ((art206Evaluate f).trusteeLiableForDamages = .negated ↔
      f.violatedLawAdminRegOrMeetingResolution = .negated ∨
      f.harmedBondholdersInterests = .negated) := by
  unfold art206Evaluate
  exact ⟨rfl, rfl, FactStatus.and_eq_established_iff _ _, fs_and_eq_negated_iff _ _⟩

/-! ## 第207条与第208条：财务会计制度与年度财会报告编制审计 -/

/-- 第207条财会制度建设事实输入。 -/
@[legal_model] structure Art207AccountingSystemFacts where
  compliesWithLawsAndAdminRegs : FactStatus
  compliesWithMofRegulations : FactStatus
  deriving DecidableEq, Repr

/-- 第207条合规三态判定。 -/
@[legal_model] def art207Compliant (f : Art207AccountingSystemFacts) : FactStatus :=
  f.compliesWithLawsAndAdminRegs.and f.compliesWithMofRegulations

@[legal_model] def art207Model : LegalModel (Art207AccountingSystemFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 207, "1"⟩,
     "公司应当依照法律、行政法规和国务院财政部门的规定建立本公司的财务、会计制度。"⟩
    "公司须同时依照法律、行政法规与国务院财政部门（财政部）规定建立财务、会计制度。"
    "具体会计准则由《会计法》及财政部企业会计准则体系规定。"
    art207Compliant
    (externalFacts := ["公司财会制度是否符合法律、行政法规及财政部规定。"])

theorem art207_accounting_system_iff (f : Art207AccountingSystemFacts) :
    (art207Compliant f = .established ↔
      f.compliesWithLawsAndAdminRegs = .established ∧ f.compliesWithMofRegulations = .established) ∧
    (art207Compliant f = .negated ↔
      f.compliesWithLawsAndAdminRegs = .negated ∨ f.compliesWithMofRegulations = .negated) := by
  unfold art207Compliant
  exact ⟨FactStatus.and_eq_established_iff _ _, fs_and_eq_negated_iff _ _⟩

/-- 第208条年度财务会计报告编制与审计事实输入。 -/
@[legal_model] structure Art208AnnualReportFacts where
  preparedAtFiscalYearEnd : FactStatus
  auditedByAccountingFirmLawfully : FactStatus
  preparedPerLawAdminRegAndMof : FactStatus
  deriving DecidableEq, Repr

/-- 第208条合规三态判定。 -/
@[legal_model] def art208Compliant (f : Art208AnnualReportFacts) : FactStatus :=
  FactStatus.all
    [f.preparedAtFiscalYearEnd,
     f.auditedByAccountingFirmLawfully,
     f.preparedPerLawAdminRegAndMof]

@[legal_model] def art208Model : LegalModel (Art208AnnualReportFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 208, "1"⟩,
     "公司应当在每一会计年度终了时编制财务会计报告，并依法经会计师事务所审计。"⟩
    "公司须在每一会计年度终了时依法律、行政法规及财政部规定编制财务会计报告，并依法经会计师事务所审计。"
    "本条“依法”包含小微企业等特别法对审计范围的配套规范。"
    art208Compliant
    (supporting :=
      [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 208, "2"⟩,
        "财务会计报告应当依照法律、行政法规和国务院财政部门的规定制作。"⟩ "第208条第2款。"])
    (externalFacts := ["会计年度终了报告编制、依法审计及制作合规状态。"])

theorem art208_annual_report_iff (f : Art208AnnualReportFacts) :
    (art208Compliant f = .established ↔
      f.preparedAtFiscalYearEnd = .established ∧
      f.auditedByAccountingFirmLawfully = .established ∧
      f.preparedPerLawAdminRegAndMof = .established) ∧
    (art208Compliant f = .negated ↔
      f.preparedAtFiscalYearEnd = .negated ∨
      f.auditedByAccountingFirmLawfully = .negated ∨
      f.preparedPerLawAdminRegAndMof = .negated) := by
  unfold art208Compliant
  constructor
  · simp only [FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
  · simp only [fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left]

/-! ## 第209条：财务会计报告送交、年会前20日置备与公开发行公司公告 -/

/-- 第209条财务会计报告送交/置备/公告事实输入。 -/
@[legal_model] structure Art209ReportDeliveryFacts where
  isLlc : FactStatus
  llcDeliveredWithinCharterDeadline : FactStatus
  isJsc : FactStatus
  jscPlacedAtCompanyForInspection : FactStatus
  daysPlacedBeforeAnnualMeeting : Nat
  isPublicOfferingJsc : FactStatus
  publicJscPublishedReport : FactStatus
  deriving DecidableEq, Repr

/-- 第209条合规三态判定。 -/
@[legal_model] def art209Compliant (f : Art209ReportDeliveryFacts) : FactStatus :=
  let llcRule := fsImplies f.isLlc f.llcDeliveredWithinCharterDeadline
  let jscRule :=
    fsImplies f.isJsc
      (FactStatus.all
        [f.jscPlacedAtCompanyForInspection,
         FactStatus.ofBool (decide (20 ≤ f.daysPlacedBeforeAnnualMeeting)),
         fsImplies f.isPublicOfferingJsc f.publicJscPublishedReport])
  llcRule.and jscRule

@[legal_model] def art209Model : LegalModel (Art209ReportDeliveryFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 209, "1"⟩,
     "有限责任公司应当按照公司章程规定的期限将财务会计报告送交各股东。"⟩
    "有限责任公司按章程期限送交各股东；股份有限公司须在股东会年会召开20日前将财会报告置备于本公司供股东查阅，公开发行股份的股份有限公司还应当公告其财会报告。"
    "精确自然日门槛为置备提前天数 `≥ 20` 日。"
    art209Compliant
    (supporting :=
      [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 209, "2"⟩,
        "股份有限公司的财务会计报告应当在召开股东会年会的二十日前置备于本公司，供股东查阅；公开发行股份的股份有限公司应当公告其财务会计报告。"⟩
        "第209条第2款规定股份公司20日前置备及公开发行股份公司公告义务。"])
    (externalFacts := ["公司类型、章程送交履行情况、年会前置备天数及公开发行公司公告状态。"])

theorem art209_report_delivery_iff (f : Art209ReportDeliveryFacts) :
    (art209Compliant f = .established ↔
      (f.isLlc = .negated ∨ f.llcDeliveredWithinCharterDeadline = .established) ∧
      (f.isJsc = .negated ∨
       (f.jscPlacedAtCompanyForInspection = .established ∧
        20 ≤ f.daysPlacedBeforeAnnualMeeting ∧
        (f.isPublicOfferingJsc = .negated ∨ f.publicJscPublishedReport = .established)))) ∧
    (art209Compliant f = .negated ↔
      (f.isLlc = .established ∧ f.llcDeliveredWithinCharterDeadline = .negated) ∨
      (f.isJsc = .established ∧
       (f.jscPlacedAtCompanyForInspection = .negated ∨
        f.daysPlacedBeforeAnnualMeeting < 20 ∨
        (f.isPublicOfferingJsc = .established ∧ f.publicJscPublishedReport = .negated)))) := by
  unfold art209Compliant
  constructor
  · rw [FactStatus.and_eq_established_iff, (fsImplies_iff _ _).1, (fsImplies_iff _ _).1]
    simp only [FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, (fs_ofBool_iff _).1, decide_eq_true_eq, (fsImplies_iff _ _).1]
  · rw [fs_and_eq_negated_iff, (fsImplies_iff _ _).2, (fsImplies_iff _ _).2]
    simp only [fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, (fs_ofBool_iff _).2, decide_eq_false_iff_not,
      Nat.not_le, (fsImplies_iff _ _).2]

/-! ## 第210条：税后利润分配、法定公积金10%提取/50%封顶、先弥亏与库存股不分红 -/

/-- 第210条利润分配与法定公积金提取事实输入（金额单位：分）。
计量时点约定：
1. 若公司已在本次当年利润分配前按第214条等法定程序实际完成公积金补亏冲抵，推荐直接以冲抵后净值入参：`uncoveredPriorLossFen` 填剩余未弥补亏损净额（已全额冲抵则为 `0`），`existingStatutoryReserveFen` 填冲抵后现有法定公积金累计额；
2. 若 `uncoveredPriorLossFen > 0` 为进入本次分配流程时尚未以当年利润弥补的账面以前年度亏损额，则须通过 `profitUsedToCoverLossFirstFen` 与独立核验字段 `otherLawfulLossOffsetFen`、`otherLawfulLossOffsetCompleted` 证明全部未弥补亏损确已实际弥补，不得仅凭账面 `existingStatutoryReserveFen ≥ uncoveredPriorLossFen` 推定亏损已经弥补；若同步动用法定公积金冲抵，`existingStatutoryReserveFen` 应以实际留存额核验第210条第1款50%封顶，不得重复计入已冲抵耗用部分。 -/
@[legal_model] structure Art210ProfitDistributionFacts where
  registeredCapitalFen : Nat
  existingStatutoryReserveFen : Nat
  uncoveredPriorLossFen : Nat
  otherLawfulLossOffsetFen : Nat
  otherLawfulLossOffsetCompleted : FactStatus
  currentAfterTaxProfitFen : Nat
  profitUsedToCoverLossFirstFen : Nat
  extractedStatutoryReserveFen : Nat
  discretionaryReserveApprovedByShareholders : FactStatus
  extractedDiscretionaryReserveFen : Nat
  followsStatutoryOrExceptionDistributionRatio : FactStatus
  treasurySharesExcludedFromDividend : FactStatus
  deriving DecidableEq, Repr

/-- 第210条第1款：法定公积金累计额是否已达注册资本50%以上（可不再提取）。 -/
@[legal_model] def art210StatutoryCapReached (registeredCapitalFen existingStatutoryReserveFen : Nat) :
    Bool :=
  decide (0 < registeredCapitalFen ∧ registeredCapitalFen ≤ 2 * existingStatutoryReserveFen)

/-- 第210条利润分配全序合规三态判定（仅限当年税后利润来源口径，不含未显式建模的往年未分配利润余额）：
1. 第210条第2款（法定公积金不足时的强制当年利润补亏路径）：若现有法定公积金不足以弥补 `uncoveredPriorLossFen`，则提取法定公积金前须先用当年利润弥补亏损（至少用足 `min uncoveredPriorLossFen currentAfterTaxProfitFen`）；当现有法定公积金不少于未弥补亏损时，第2款不强制限定必须走当年利润补亏路径，也不将第214条公积金补亏许可改为法定必用顺序；
2. 第210条第4款（分红前亏损确已实际弥补的实质前提）：无论第2款是否触发，分配当年所余税后利润前均须证成 `uncoveredPriorLossFen` 已全部实际弥补——要么已由 `profitUsedToCoverLossFirstFen` 全额覆盖（含输入时已实际冲抵致 `uncoveredPriorLossFen = 0` 的情形），要么差额部分确已由 `otherLawfulLossOffsetFen` 覆盖且 `otherLawfulLossOffsetCompleted = .established`；仅有账面公积金余额而未实际冲抵（`otherLawfulLossOffsetFen` 不足或 `otherLawfulLossOffsetCompleted = .negated`）判不合规（`.negated`），实际冲抵状态未查明（`.undetermined`）保持 `.undetermined`；
3. 弥补亏损、提取法定公积金与提取任意公积金三项之和不得超过当年税后利润总额（以加法总和约束避免自然数减法截断，杜绝凭空补足）；
4. 若法定公积金未达注册资本50%，则须从弥补亏损后的税后利润提取至少10%列入法定公积金（`profitAfterLoss ≤ 10 * extracted`）；
5. 若提取任意公积金（`> 0`），须经股东会决议且在弥亏及法定公积金提取后仍有当期税后利润余额可支取；
6. 剩余税后利润须遵循法定分配比例或全体股东约定/章程例外，且公司持有的本公司股份（库存股）不得分配利润。 -/
@[legal_model] def art210DistributionCompliant (f : Art210ProfitDistributionFacts) : FactStatus :=
  let needLossCover :=
    if f.existingStatutoryReserveFen < f.uncoveredPriorLossFen then
      min f.uncoveredPriorLossFen f.currentAfterTaxProfitFen
    else 0
  let profitFirstLossCoverOk :=
    FactStatus.ofBool
      (decide (needLossCover ≤ f.profitUsedToCoverLossFirstFen ∧
               f.profitUsedToCoverLossFirstFen ≤ f.currentAfterTaxProfitFen))
  let allPriorLossActuallyCoveredOk : FactStatus :=
    if f.uncoveredPriorLossFen ≤ f.profitUsedToCoverLossFirstFen then
      .established
    else if f.uncoveredPriorLossFen ≤
        f.profitUsedToCoverLossFirstFen + f.otherLawfulLossOffsetFen then
      f.otherLawfulLossOffsetCompleted
    else
      .negated
  let profitAfterLoss := f.currentAfterTaxProfitFen - f.profitUsedToCoverLossFirstFen
  let statutoryExtractionOk :=
    FactStatus.ofBool
      (decide (art210StatutoryCapReached f.registeredCapitalFen f.existingStatutoryReserveFen = true ∨
               profitAfterLoss ≤ 10 * f.extractedStatutoryReserveFen))
  let totalWithinCurrentProfitOk :=
    FactStatus.ofBool
      (decide (f.profitUsedToCoverLossFirstFen + f.extractedStatutoryReserveFen +
               f.extractedDiscretionaryReserveFen ≤ f.currentAfterTaxProfitFen))
  let discretionaryOk :=
    if 0 < f.extractedDiscretionaryReserveFen then
      f.discretionaryReserveApprovedByShareholders
    else .established
  FactStatus.all
    [profitFirstLossCoverOk,
     allPriorLossActuallyCoveredOk,
     statutoryExtractionOk,
     totalWithinCurrentProfitOk,
     discretionaryOk,
     f.followsStatutoryOrExceptionDistributionRatio,
     f.treasurySharesExcludedFromDividend]

@[legal_model] def art210Model : LegalModel (Art210ProfitDistributionFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 210, "1"⟩,
     "公司分配当年税后利润时，应当提取利润的百分之十列入公司法定公积金。公司法定公积金累计额为公司注册资本的百分之五十以上的，可以不再提取。"⟩
    "利润分配须严格遵循“先核验亏损实际弥补（法定公积金不足时须先用当年利润补亏；法定公积金充足时仍须证成未弥补亏损已由当年利润或经核实的其他合法途径实际冲抵，仅账面余额足够不足以推定已弥补）→提10%法定公积金（累计达注册资本50%可止）→可选股东会决议在剩余税后利润余额内提任意公积金→按实缴出资/持股比例或合法例外分配→库存股不得分红”的法定瀑布顺序。"
    "全部金额采用整数分，10%与50%比例采用精确交叉相乘，并以总和约束（补亏+法定公积金+任意公积金 ≤ 当年税后利润）避免自然数减法截断；显式区分第210条第2款“法定公积金是否足以弥亏”与第210条第4款“亏损是否已实际弥补”——不因第214条允许以公积金补亏而将其转化为法定必用顺序，也不因账面存在足够公积金余额即推定亏损已经实际冲抵，冲抵状态待核时保持 `.undetermined`；本模型适用域限定为以当年税后利润为唯一分配来源（若另有往年未分配利润等可动用余额须另行显式建模，不得凭空补足）；注意本条第1款50%封顶仅计“法定公积金”，区别于第225条第3款计“法定公积金和任意公积金”。"
    art210DistributionCompliant
    (supporting :=
      [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 210, "2"⟩,
        "公司的法定公积金不足以弥补以前年度亏损的，在依照前款规定提取法定公积金之前，应当先用当年利润弥补亏损。"⟩ "第210条第2款。",
       .related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 210, "3"⟩,
        "公司从税后利润中提取法定公积金后，经股东会决议，还可以从税后利润中提取任意公积金。"⟩ "第210条第3款。",
       .related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 210, "4"⟩,
        "公司弥补亏损和提取公积金后所余税后利润，有限责任公司按照股东实缴的出资比例分配利润，全体股东约定不按照出资比例分配利润的除外；股份有限公司按照股东所持有的股份比例分配利润，公司章程另有规定的除外。"⟩ "第210条第4款。",
       .related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 210, "5"⟩,
        "公司持有的本公司股份不得分配利润。"⟩ "第210条第5款。"])
    (externalFacts := ["注册资本、既有法定公积金、未弥补以前年度亏损及计量时点、非当年利润途径实际冲抵亏损额及完成核验状态、当年税后利润（无未显式列明的其他可动用余额）、当年利润补亏与公积金提取额及分配比例/库存股排除情况。"])

theorem art210_profit_distribution_iff (f : Art210ProfitDistributionFacts) :
    let needLossCover :=
      if f.existingStatutoryReserveFen < f.uncoveredPriorLossFen then
        min f.uncoveredPriorLossFen f.currentAfterTaxProfitFen
      else 0
    let profitAfterLoss := f.currentAfterTaxProfitFen - f.profitUsedToCoverLossFirstFen
    (art210DistributionCompliant f = .established ↔
      needLossCover ≤ f.profitUsedToCoverLossFirstFen ∧
      f.profitUsedToCoverLossFirstFen ≤ f.currentAfterTaxProfitFen ∧
      (f.uncoveredPriorLossFen ≤ f.profitUsedToCoverLossFirstFen ∨
        (f.uncoveredPriorLossFen ≤ f.profitUsedToCoverLossFirstFen + f.otherLawfulLossOffsetFen ∧
         f.otherLawfulLossOffsetCompleted = .established)) ∧
      (art210StatutoryCapReached f.registeredCapitalFen f.existingStatutoryReserveFen = true ∨
       profitAfterLoss ≤ 10 * f.extractedStatutoryReserveFen) ∧
      f.profitUsedToCoverLossFirstFen + f.extractedStatutoryReserveFen +
        f.extractedDiscretionaryReserveFen ≤ f.currentAfterTaxProfitFen ∧
      (0 < f.extractedDiscretionaryReserveFen →
        f.discretionaryReserveApprovedByShareholders = .established) ∧
      f.followsStatutoryOrExceptionDistributionRatio = .established ∧
      f.treasurySharesExcludedFromDividend = .established) ∧
    (art210DistributionCompliant f = .negated ↔
      ¬ (needLossCover ≤ f.profitUsedToCoverLossFirstFen ∧
         f.profitUsedToCoverLossFirstFen ≤ f.currentAfterTaxProfitFen) ∨
      (f.profitUsedToCoverLossFirstFen < f.uncoveredPriorLossFen ∧
        (f.profitUsedToCoverLossFirstFen + f.otherLawfulLossOffsetFen < f.uncoveredPriorLossFen ∨
         f.otherLawfulLossOffsetCompleted = .negated)) ∨
      ¬ (art210StatutoryCapReached f.registeredCapitalFen f.existingStatutoryReserveFen = true ∨
         profitAfterLoss ≤ 10 * f.extractedStatutoryReserveFen) ∨
      ¬ (f.profitUsedToCoverLossFirstFen + f.extractedStatutoryReserveFen +
           f.extractedDiscretionaryReserveFen ≤ f.currentAfterTaxProfitFen) ∨
      (0 < f.extractedDiscretionaryReserveFen ∧
       f.discretionaryReserveApprovedByShareholders = .negated) ∨
      f.followsStatutoryOrExceptionDistributionRatio = .negated ∨
      f.treasurySharesExcludedFromDividend = .negated) := by
  intro needLossCover profitAfterLoss
  unfold art210DistributionCompliant
  by_cases h1 : f.uncoveredPriorLossFen ≤ f.profitUsedToCoverLossFirstFen
  · by_cases hd : 0 < f.extractedDiscretionaryReserveFen
    · constructor
      · simp only [h1, hd, ↓reduceIte, FactStatus.all_eq_established_iff, List.mem_cons,
          List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, (fs_ofBool_iff _).1,
          decide_eq_true_eq, true_implies, true_or, true_and, and_assoc]
        exact Iff.rfl
      · have hnotlt : ¬ f.profitUsedToCoverLossFirstFen < f.uncoveredPriorLossFen :=
          Nat.not_lt.mpr h1
        simp only [h1, hd, hnotlt, ↓reduceIte, fs_all_eq_negated_iff, List.mem_cons,
          List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, (fs_ofBool_iff _).2,
          decide_eq_false_iff_not, reduceCtorEq, false_and, false_or, true_and]
        exact Iff.rfl
    · constructor
      · simp only [h1, hd, ↓reduceIte, FactStatus.all_eq_established_iff, List.mem_cons,
          List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, (fs_ofBool_iff _).1,
          decide_eq_true_eq, false_implies, true_or, true_and, and_assoc]
        exact Iff.rfl
      · have hnotlt : ¬ f.profitUsedToCoverLossFirstFen < f.uncoveredPriorLossFen :=
          Nat.not_lt.mpr h1
        simp only [h1, hd, hnotlt, ↓reduceIte, fs_all_eq_negated_iff, List.mem_cons,
          List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, (fs_ofBool_iff _).2,
          decide_eq_false_iff_not, reduceCtorEq, false_and, false_or]
        exact Iff.rfl
  · have hlt : f.profitUsedToCoverLossFirstFen < f.uncoveredPriorLossFen := Nat.lt_of_not_ge h1
    by_cases h2 : f.uncoveredPriorLossFen ≤
        f.profitUsedToCoverLossFirstFen + f.otherLawfulLossOffsetFen
    · have hnotlt2 :
          ¬ f.profitUsedToCoverLossFirstFen + f.otherLawfulLossOffsetFen <
              f.uncoveredPriorLossFen :=
        Nat.not_lt.mpr h2
      by_cases hd : 0 < f.extractedDiscretionaryReserveFen
      · constructor
        · simp only [h1, h2, hd, ↓reduceIte, FactStatus.all_eq_established_iff, List.mem_cons,
            List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, (fs_ofBool_iff _).1,
            decide_eq_true_eq, true_implies, true_and, false_or, and_assoc]
          exact Iff.rfl
        · simp only [h1, h2, hlt, hnotlt2, hd, ↓reduceIte, fs_all_eq_negated_iff, List.mem_cons,
            List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, (fs_ofBool_iff _).2,
            decide_eq_false_iff_not, true_and, false_or]
          exact Iff.rfl
      · constructor
        · simp only [h1, h2, hd, ↓reduceIte, FactStatus.all_eq_established_iff, List.mem_cons,
            List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, (fs_ofBool_iff _).1,
            decide_eq_true_eq, false_implies, true_and, false_or, and_assoc]
          exact Iff.rfl
        · simp only [h1, h2, hlt, hnotlt2, hd, ↓reduceIte, fs_all_eq_negated_iff, List.mem_cons,
            List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, (fs_ofBool_iff _).2,
            decide_eq_false_iff_not, reduceCtorEq, false_and, false_or, true_and]
          exact Iff.rfl
    · have hlt2 :
          f.profitUsedToCoverLossFirstFen + f.otherLawfulLossOffsetFen < f.uncoveredPriorLossFen :=
        Nat.lt_of_not_ge h2
      by_cases hd : 0 < f.extractedDiscretionaryReserveFen
      · constructor
        · simp only [h1, h2, hd, ↓reduceIte, FactStatus.all_eq_established_iff, List.mem_cons,
            List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, (fs_ofBool_iff _).1,
            decide_eq_true_eq, reduceCtorEq, false_and, and_false]
        · simp only [h1, h2, hlt, hlt2, hd, ↓reduceIte, fs_all_eq_negated_iff, List.mem_cons,
            List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, (fs_ofBool_iff _).2,
            decide_eq_false_iff_not, true_or, or_true, true_and]
      · constructor
        · simp only [h1, h2, hd, ↓reduceIte, FactStatus.all_eq_established_iff, List.mem_cons,
            List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, (fs_ofBool_iff _).1,
            decide_eq_true_eq, reduceCtorEq, false_and, and_false]
        · simp only [h1, h2, hlt, hlt2, hd, ↓reduceIte, fs_all_eq_negated_iff, List.mem_cons,
            List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, (fs_ofBool_iff _).2,
            decide_eq_false_iff_not, true_or, or_true, true_and]

/-- 第210条第3款任意公积金余额上限边界见证（当年税后利润 100 万元、无亏损、法定提 10 万元，余 90 万元）：
1. 股东会决议提 80 万元或恰好提满 90 万元（90,000,000 分）均合规（`.established`）；
2. 股东会决议多提 1 分（90,000,001 分）或提 95 万元（合计 105 万元）均超出当期利润余额，判不合规（`.negated`）；
3. 提 90 万元但无股东会决议（`.negated`）判不合规（`.negated`），决议未核（`.undetermined`）保持 `.undetermined`；
4. 即使决议未核，只要任意提取超额 1 分仍确定判不合规（`.negated`）。 -/
theorem art210_discretionary_reserve_balance_boundaries :
    let mk (discFen : Nat) (approved : FactStatus) : Art210ProfitDistributionFacts :=
      { registeredCapitalFen := 1000000000
        existingStatutoryReserveFen := 0
        uncoveredPriorLossFen := 0
        otherLawfulLossOffsetFen := 0
        otherLawfulLossOffsetCompleted := .established
        currentAfterTaxProfitFen := 100000000
        profitUsedToCoverLossFirstFen := 0
        extractedStatutoryReserveFen := 10000000
        discretionaryReserveApprovedByShareholders := approved
        extractedDiscretionaryReserveFen := discFen
        followsStatutoryOrExceptionDistributionRatio := .established
        treasurySharesExcludedFromDividend := .established }
    art210DistributionCompliant (mk 80000000 .established) = .established ∧
    art210DistributionCompliant (mk 90000000 .established) = .established ∧
    art210DistributionCompliant (mk 90000001 .established) = .negated ∧
    art210DistributionCompliant (mk 95000000 .established) = .negated ∧
    art210DistributionCompliant (mk 90000000 .negated) = .negated ∧
    art210DistributionCompliant (mk 90000000 .undetermined) = .undetermined ∧
    art210DistributionCompliant (mk 90000001 .undetermined) = .negated := by
  decide

/-- 第210条第2、4款“账面公积金足以弥亏”与“亏损确已实际弥补”区分边界见证
（当年税后利润 100 万元、注册资本 1000 万元、已有法定公积金 50 万元、任意提取 0、分配比例与库存股条件均满足）：
1. 分配前已按程序以公积金弥补旧亏，输入时待弥亏为 0、另提法定 10 万元 → 成立（`.established`）；
2. 账上仍有未弥补旧亏 20 万元，仅有 50 万元账面法定公积金余额但既未实际以公积金冲抵（`otherOffset = 0`）也未用当年利润补亏，仍提法定 10 万元 → 不合规（`.negated`，即便 `otherCompleted` 为 `.undetermined` 亦判 `.negated`）；
3. 账上未弥补旧亏 20 万元，申报 20 万元其他途径冲抵但核查未实际实施（`otherCompleted = .negated`）→ 不合规（`.negated`）；
4. 账上未弥补旧亏 20 万元，确已通过其他合法途径实际冲抵 20 万元（`otherCompleted = .established`）、另提法定 10 万元 → 成立（`.established`）；
5. 账上未弥补旧亏 20 万元，申报其他途径冲抵 20 万元但实际冲抵状态待核（`otherCompleted = .undetermined`）→ 未决（`.undetermined`），不作肯定；
6. 不将第214条公积金补亏许可改为法定必用顺序：虽有 50 万元账面法定公积金，公司仍可选择不动用公积金而直接用当年利润先补亏 20 万元，再按余利 80 万元提取 8 万元法定公积金 → 成立（`.established`）；
7. 当年利润补亏 10 万元 + 经核实其他合法途径实际冲抵 10 万元 + 按余利 90 万元提取 9 万元法定公积金 → 成立（`.established`）。 -/
theorem art210_actual_loss_offset_boundaries :
    let mk (uncoveredFen otherOffsetFen profitLossFen statExtFen : Nat)
        (otherCompleted : FactStatus) : Art210ProfitDistributionFacts :=
      { registeredCapitalFen := 1000000000
        existingStatutoryReserveFen := 50000000
        uncoveredPriorLossFen := uncoveredFen
        otherLawfulLossOffsetFen := otherOffsetFen
        otherLawfulLossOffsetCompleted := otherCompleted
        currentAfterTaxProfitFen := 100000000
        profitUsedToCoverLossFirstFen := profitLossFen
        extractedStatutoryReserveFen := statExtFen
        discretionaryReserveApprovedByShareholders := .established
        extractedDiscretionaryReserveFen := 0
        followsStatutoryOrExceptionDistributionRatio := .established
        treasurySharesExcludedFromDividend := .established }
    art210DistributionCompliant (mk 0 0 0 10000000 .negated) = .established ∧
    art210DistributionCompliant (mk 20000000 0 0 10000000 .negated) = .negated ∧
    art210DistributionCompliant (mk 20000000 0 0 10000000 .undetermined) = .negated ∧
    art210DistributionCompliant (mk 20000000 20000000 0 10000000 .negated) = .negated ∧
    art210DistributionCompliant (mk 20000000 20000000 0 10000000 .established) = .established ∧
    art210DistributionCompliant (mk 20000000 20000000 0 10000000 .undetermined) = .undetermined ∧
    art210DistributionCompliant (mk 20000000 0 20000000 8000000 .negated) = .established ∧
    art210DistributionCompliant (mk 20000000 10000000 10000000 9000000 .established) = .established := by
  decide

/-! ## 第211条：违法分配利润退还义务与股东及董监高赔偿责任 -/

/-- 第211条违法分红退还与赔偿事实输入。 -/
@[legal_model] structure Art211IllegalDividendFacts where
  distributedInViolationOfLaw : FactStatus
  causedLossToCompany : FactStatus
  deriving DecidableEq, Repr

/-- 第211条退还利润与赔偿责任综合结果。 -/
@[legal_model] structure Art211Outcome where
  shareholderMustReturnProfit : FactStatus
  shareholderAndResponsibleDoLiableForLoss : FactStatus
  deriving DecidableEq, Repr

/-- 第211条三态评估。 -/
@[legal_model] def art211Evaluate (f : Art211IllegalDividendFacts) : Art211Outcome :=
  { shareholderMustReturnProfit := f.distributedInViolationOfLaw
    shareholderAndResponsibleDoLiableForLoss :=
      f.distributedInViolationOfLaw.and f.causedLossToCompany }

@[legal_model] def art211Model : LegalModel (Art211IllegalDividendFacts → Art211Outcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 211, "1"⟩,
     "公司违反本法规定向股东分配利润的，股东应当将违反规定分配的利润退还公司；给公司造成损失的，股东及负有责任的董事、监事、高级管理人员应当承担赔偿责任。"⟩
    "违法分红时股东负法定退还义务；给公司造成损失的，股东与负有责任的董监高还须承担赔偿责任。"
    "2023年修订新增“给公司造成损失的，股东及负有责任的董事、监事、高级管理人员应当承担赔偿责任”规则。"
    art211Evaluate
    (externalFacts := ["分红是否违反本法规定及是否给公司造成损失。"])

theorem art211_illegal_dividend_full_iff (f : Art211IllegalDividendFacts) :
    (art211Evaluate f).shareholderMustReturnProfit = f.distributedInViolationOfLaw ∧
    ((art211Evaluate f).shareholderAndResponsibleDoLiableForLoss = .established ↔
      f.distributedInViolationOfLaw = .established ∧ f.causedLossToCompany = .established) ∧
    ((art211Evaluate f).shareholderAndResponsibleDoLiableForLoss = .negated ↔
      f.distributedInViolationOfLaw = .negated ∨ f.causedLossToCompany = .negated) := by
  unfold art211Evaluate
  exact ⟨rfl, FactStatus.and_eq_established_iff _ _, fs_and_eq_negated_iff _ _⟩

/-! ## 第212条：股东会分红决议起六个月内精确公历分配期限（2023年新增） -/

/-- 第212条分红执行期限事实输入。 -/
@[legal_model] structure Art212DividendDeadlineFacts where
  shareholderProfitResolutionAdopted : FactStatus
  resolutionDate : Ymd
  actualDistributionDate : Ymd
  deriving DecidableEq, Repr

/-- 第212条精确公历6个月内完成分红检查（`resolutionDate ≤ actualDistributionDate ≤ addMonthsClamped? resDate 6`；非法日期失败关闭返回 `.undetermined`）。 -/
@[legal_model] def art212WithinSixMonths (resDate distDate : Ymd) : FactStatus :=
  if !resDate.valid || !distDate.valid then .undetermined
  else
    match resDate.addMonthsClamped? 6 with
    | none => .undetermined
    | some deadline =>
        FactStatus.ofBool (resDate.le distDate && distDate.le deadline)

/-- 第212条董事会按期分配合规三态判定。 -/
@[legal_model] def art212DistributionTimely (f : Art212DividendDeadlineFacts) : FactStatus :=
  fsImplies f.shareholderProfitResolutionAdopted
    (art212WithinSixMonths f.resolutionDate f.actualDistributionDate)

@[legal_model] def art212Model : LegalModel (Art212DividendDeadlineFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 212, "1"⟩,
     "股东会作出分配利润的决议的，董事会应当在股东会决议作出之日起六个月内进行分配。"⟩
    "股东会作出分配利润决议后，董事会须在决议作出之日起六个月精确公历期间内完成分配。"
    "使用 `Ymd.addMonthsClamped? 6` 精确公历计算，无180天近似。"
    art212DistributionTimely
    (externalFacts := ["股东会分红决议是否作出、决议日期与董事会实际分配日期。"])

theorem art212_dividend_deadline_full_characterization (r d : Ymd) :
    (art212WithinSixMonths r d = .established ↔
      r.valid = true ∧ d.valid = true ∧
      ∃ e, r.addMonthsClamped? 6 = some e ∧ r.le d = true ∧ d.le e = true) ∧
    (art212WithinSixMonths r d = .negated ↔
      r.valid = true ∧ d.valid = true ∧
      ∃ e, r.addMonthsClamped? 6 = some e ∧ ¬ (r.le d = true ∧ d.le e = true)) ∧
    (art212WithinSixMonths r d = .undetermined ↔
      r.valid = false ∨ d.valid = false ∨ r.addMonthsClamped? 6 = none) := by
  unfold art212WithinSixMonths
  cases hr : r.valid <;> cases hd : d.valid
  · simp
  · simp
  · simp
  · simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, true_and]
    cases he : r.addMonthsClamped? 6 with
    | none => simp
    | some e =>
      cases h1 : r.le d <;> cases h2 : d.le e <;> simp [FactStatus.ofBool, h2]

theorem art212_distribution_timely_iff (f : Art212DividendDeadlineFacts) :
    (art212DistributionTimely f = .established ↔
      f.shareholderProfitResolutionAdopted = .negated ∨
      art212WithinSixMonths f.resolutionDate f.actualDistributionDate = .established) ∧
    (art212DistributionTimely f = .negated ↔
      f.shareholderProfitResolutionAdopted = .established ∧
      art212WithinSixMonths f.resolutionDate f.actualDistributionDate = .negated) := by
  unfold art212DistributionTimely
  exact fsImplies_iff _ _

/-! ## 第213条：资本公积金法定来源 -/

/-- 第213条资本公积金三项来源明列枚举。 -/
@[legal_model, legal_non_action] inductive Art213CapitalReserveSource where
  | parValueSharePremium
  | noParProceedsNotInRegisteredCapital
  | mofPrescribedOtherItem
  deriving DecidableEq, Repr

@[legal_model] def art213Sources : LegalModel (List Art213CapitalReserveSource) :=
  LegalModel.ofAtoms
    (Reading.literal
      ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 213, "1"⟩,
       "公司以超过股票票面金额的发行价格发行股份所得的溢价款、发行无面额股所得股款未计入注册资本的金额以及国务院财政部门规定列入资本公积金的其他项目，应当列为公司资本公积金。"⟩
      "第213条明列股票溢价发行款、无面额股未计入注册资本部分及财政部规定其他项目三类资本公积金法定来源。"
      "衔接第142条第3款无面额股制度。")
    [("超过股票票面金额的发行价格发行股份所得的溢价款", .parValueSharePremium),
     ("发行无面额股所得股款未计入注册资本的金额", .noParProceedsNotInRegisteredCapital),
     ("国务院财政部门规定列入资本公积金的其他项目", .mofPrescribedOtherItem)]

@[legal_model] def art213SourcesMapping : LegalModel.EnumerationMapping art213Sources :=
  art213Sources.mapAtoms
    [("超过股票票面金额的发行价格发行股份所得的溢价款", .parValueSharePremium),
     ("发行无面额股所得股款未计入注册资本的金额", .noParProceedsNotInRegisteredCapital),
     ("国务院财政部门规定列入资本公积金的其他项目", .mofPrescribedOtherItem)]

/-- 第213条资本公积金归集事实输入。 -/
@[legal_model] structure Art213CapitalReserveFacts where
  source : Art213CapitalReserveSource
  receivedSuchAmount : FactStatus
  creditedToCapitalReserve : FactStatus
  deriving DecidableEq, Repr

/-- 第213条合规三态判定。 -/
@[legal_model] def art213Compliant (f : Art213CapitalReserveFacts) : FactStatus :=
  let covered : FactStatus :=
    match f.source with
    | .parValueSharePremium | .noParProceedsNotInRegisteredCapital | .mofPrescribedOtherItem =>
        .established
  fsImplies (covered.and f.receivedSuchAmount) f.creditedToCapitalReserve

@[legal_model] def art213Model : LegalModel (Art213CapitalReserveFacts → FactStatus) :=
  art213Sources.withExpected art213Compliant
    "属于第213条所列三项法定来源的款项应当列为公司资本公积金。"
    "与第214条第2款资本公积金依法补亏规则衔接。"

theorem art213_capital_reserve_iff (f : Art213CapitalReserveFacts) :
    (art213Compliant f = .established ↔
      f.receivedSuchAmount = .negated ∨ f.creditedToCapitalReserve = .established) ∧
    (art213Compliant f = .negated ↔
      f.receivedSuchAmount = .established ∧ f.creditedToCapitalReserve = .negated) := by
  unfold art213Compliant
  have hc :
      (match f.source with
       | .parValueSharePremium | .noParProceedsNotInRegisteredCapital
       | .mofPrescribedOtherItem => FactStatus.established) = .established := by
    cases f.source <;> rfl
  simp only [hc, FactStatus.established_and]
  exact fsImplies_iff _ _

/-! ## 第214条：公积金用途、补亏顺位（含资本公积金）与转增注册资本25%留存底线 -/

/-- 第214条公积金补亏顺位与法定公积金转增留存底线事实输入（金额单位：分）。 -/
@[legal_model] structure Art214ReserveUseFacts where
  usedForStatutoryPurpose : FactStatus
  usesCapitalReserveToCoverLoss : FactStatus
  discretionaryAndStatutoryExhausted : FactStatus
  compliesWithCapitalReserveLossRules : FactStatus
  convertsStatutoryReserveToCapital : FactStatus
  preConversionRegisteredCapitalFen : Nat
  retainedStatutoryReserveAfterConversionFen : Nat
  deriving DecidableEq, Repr

/-- 第214条全分支合规三态判定：
1. 公积金须用于弥补亏损、扩大生产经营或转为增加注册资本；
2. 动用资本公积金补亏须以任意公积金和法定公积金已用尽仍不能弥补为前提，并符合相关规定；
3. 法定公积金转增注册资本时，留存的该项公积金不得少于转增前公司注册资本的25%（`preCap ≤ 4 * retained`）。 -/
@[legal_model] def art214ReserveUseCompliant (f : Art214ReserveUseFacts) : FactStatus :=
  let capitalReserveLossStep :=
    fsImplies f.usesCapitalReserveToCoverLoss
      (f.discretionaryAndStatutoryExhausted.and f.compliesWithCapitalReserveLossRules)
  let retentionFloorStep :=
    fsImplies f.convertsStatutoryReserveToCapital
      (FactStatus.ofBool
        (decide (f.preConversionRegisteredCapitalFen ≤
                 4 * f.retainedStatutoryReserveAfterConversionFen)))
  FactStatus.all [f.usedForStatutoryPurpose, capitalReserveLossStep, retentionFloorStep]

@[legal_model] def art214Model : LegalModel (Art214ReserveUseFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 214, "1"⟩,
     "公司的公积金用于弥补公司的亏损、扩大公司生产经营或者转为增加公司注册资本。"⟩
    "公积金限用于补亏、扩产或转增注册资本；补亏须先用任意公积金和法定公积金，仍不能弥补方可按规定动用资本公积金；法定公积金转增注册资本后留存不少于转增前注册资本的25%。"
    "2023年修订废除旧法绝对禁止资本公积金补亏的规则，确立先任意/法定公积金、后资本公积金的严格补亏顺位（配套财政部财资〔2025〕101号通知）。"
    art214ReserveUseCompliant
    (supporting :=
      [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 214, "2"⟩,
        "公积金弥补公司亏损，应当先使用任意公积金和法定公积金；仍不能弥补的，可以按照规定使用资本公积金。"⟩
        "第214条第2款确立严格补亏顺位。",
       .related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 214, "3"⟩,
        "法定公积金转为增加注册资本时，所留存的该项公积金不得少于转增前公司注册资本的百分之二十五。"⟩
        "第214条第3款规定法定公积金转增25%留存底线。"])
    (externalFacts := ["公积金用途、动用资本公积金前任意与法定公积金是否耗尽、转增前注册资本及转增后法定公积金留存额。"])

theorem art214_reserve_use_iff (f : Art214ReserveUseFacts) :
    (art214ReserveUseCompliant f = .established ↔
      f.usedForStatutoryPurpose = .established ∧
      (f.usesCapitalReserveToCoverLoss = .negated ∨
       (f.discretionaryAndStatutoryExhausted = .established ∧
        f.compliesWithCapitalReserveLossRules = .established)) ∧
      (f.convertsStatutoryReserveToCapital = .negated ∨
       f.preConversionRegisteredCapitalFen ≤ 4 * f.retainedStatutoryReserveAfterConversionFen)) ∧
    (art214ReserveUseCompliant f = .negated ↔
      f.usedForStatutoryPurpose = .negated ∨
      (f.usesCapitalReserveToCoverLoss = .established ∧
       (f.discretionaryAndStatutoryExhausted = .negated ∨
        f.compliesWithCapitalReserveLossRules = .negated)) ∨
      (f.convertsStatutoryReserveToCapital = .established ∧
       4 * f.retainedStatutoryReserveAfterConversionFen < f.preConversionRegisteredCapitalFen)) := by
  unfold art214ReserveUseCompliant
  constructor
  · simp only [FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, (fsImplies_iff _ _).1, FactStatus.and_eq_established_iff,
      (fs_ofBool_iff _).1, decide_eq_true_eq]
  · simp only [fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, (fsImplies_iff _ _).2, fs_and_eq_negated_iff,
      (fs_ofBool_iff _).2, decide_eq_false_iff_not, Nat.not_le]

/-! ## 第215条：会计师事务所聘用、解聘决定权与解聘陈述意见权 -/

/-- 第215条会计师事务所聘用解聘事实输入。 -/
@[legal_model] structure Art215AuditorDecisionFacts where
  decidedByCharterDesignatedOrgan : FactStatus
  isDismissalVote : FactStatus
  auditorAllowedToStateOpinion : FactStatus
  deriving DecidableEq, Repr

/-- 第215条合规三态判定。 -/
@[legal_model] def art215Compliant (f : Art215AuditorDecisionFacts) : FactStatus :=
  f.decidedByCharterDesignatedOrgan.and (fsImplies f.isDismissalVote f.auditorAllowedToStateOpinion)

@[legal_model] def art215Model : LegalModel (Art215AuditorDecisionFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 215, "1"⟩,
     "公司聘用、解聘承办公司审计业务的会计师事务所，按照公司章程的规定，由股东会、董事会或者监事会决定。"⟩
    "聘用、解聘审计会计师事务所按章程由股东会、董事会或监事会决定（2023年修订新增监事会选项）；表决解聘时必须允许会计师事务所陈述意见。"
    "设置审计委员会的上市公司还须遵守第137条审计委员会过半数前置审批。"
    art215Compliant
    (supporting :=
      [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 215, "2"⟩,
        "公司股东会、董事会或者监事会就解聘会计师事务所进行表决时，应当允许会计师事务所陈述意见。"⟩
        "第215条第2款保障被解聘会计师事务所的陈述意见权。"])
    (externalFacts := ["决定机关是否符合章程、是否属解聘表决及是否允许事务所陈述意见。"])

theorem art215_auditor_decision_iff (f : Art215AuditorDecisionFacts) :
    (art215Compliant f = .established ↔
      f.decidedByCharterDesignatedOrgan = .established ∧
      (f.isDismissalVote = .negated ∨ f.auditorAllowedToStateOpinion = .established)) ∧
    (art215Compliant f = .negated ↔
      f.decidedByCharterDesignatedOrgan = .negated ∨
      (f.isDismissalVote = .established ∧ f.auditorAllowedToStateOpinion = .negated)) := by
  unfold art215Compliant
  constructor
  · rw [FactStatus.and_eq_established_iff, (fsImplies_iff _ _).1]
  · rw [fs_and_eq_negated_iff, (fsImplies_iff _ _).2]

/-! ## 第216条：向会计师事务所提供真实完整会计资料义务 -/

/-- 第216条提供会计资料事实输入。 -/
@[legal_model] structure Art216AuditMaterialsFacts where
  providedTrueAndCompleteMaterials : FactStatus
  refusedConcealedOrFalselyReported : FactStatus
  deriving DecidableEq, Repr

/-- 第216条合规三态判定。 -/
@[legal_model] def art216Compliant (f : Art216AuditMaterialsFacts) : FactStatus :=
  f.providedTrueAndCompleteMaterials.and f.refusedConcealedOrFalselyReported.not

@[legal_model] def art216Model : LegalModel (Art216AuditMaterialsFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 216, "1"⟩,
     "公司应当向聘用的会计师事务所提供真实、完整的会计凭证、会计账簿、财务会计报告及其他会计资料，不得拒绝、隐匿、谎报。"⟩
    "公司须向聘用的会计师事务所提供真实、完整的会计凭证、账簿、报告及其他会计资料，严禁拒绝、隐匿或谎报。"
    "违反本条可依第254条及《会计法》追究行政与刑事责任。"
    art216Compliant
    (externalFacts := ["会计资料提供真实完整性及是否存在拒绝、隐匿、谎报行为。"])

theorem art216_audit_materials_iff (f : Art216AuditMaterialsFacts) :
    (art216Compliant f = .established ↔
      f.providedTrueAndCompleteMaterials = .established ∧
      f.refusedConcealedOrFalselyReported = .negated) ∧
    (art216Compliant f = .negated ↔
      f.providedTrueAndCompleteMaterials = .negated ∨
      f.refusedConcealedOrFalselyReported = .established) := by
  unfold art216Compliant
  constructor
  · rw [FactStatus.and_eq_established_iff, (fs_not_iff _).1]
  · rw [fs_and_eq_negated_iff, (fs_not_iff _).2]

/-! ## 第217条：禁止另立会计账簿与禁止个人名义存储公司资金 -/

/-- 第217条账簿与资金账户禁止性规范事实输入。 -/
@[legal_model] structure Art217OffBookAndAccountFacts where
  keepsOffBookAccounts : FactStatus
  depositsCompanyFundsInPersonalAccount : FactStatus
  deriving DecidableEq, Repr

/-- 第217条合规三态判定。 -/
@[legal_model] def art217Compliant (f : Art217OffBookAndAccountFacts) : FactStatus :=
  f.keepsOffBookAccounts.not.and f.depositsCompanyFundsInPersonalAccount.not

@[legal_model] def art217Model : LegalModel (Art217OffBookAndAccountFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 217, "1"⟩,
     "公司除法定的会计账簿外，不得另立会计账簿。"⟩
    "禁止公司在法定会计账簿之外另立账簿，并禁止以任何个人名义开立账户存储公司资金。"
    "另立账簿衔接第254条行政处罚，个人名义存储公司资金同时触犯第181条第2项忠实义务禁令。"
    art217Compliant
    (supporting :=
      [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 217, "2"⟩,
        "对公司资金，不得以任何个人名义开立账户存储。"⟩ "第217条第2款。"])
    (externalFacts := ["是否存在法定账簿外另立账簿、是否存在以个人名义开立账户存储公司资金。"])

theorem art217_offbook_and_account_iff (f : Art217OffBookAndAccountFacts) :
    (art217Compliant f = .established ↔
      f.keepsOffBookAccounts = .negated ∧ f.depositsCompanyFundsInPersonalAccount = .negated) ∧
    (art217Compliant f = .negated ↔
      f.keepsOffBookAccounts = .established ∨ f.depositsCompanyFundsInPersonalAccount = .established) := by
  unfold art217Compliant
  constructor
  · rw [FactStatus.and_eq_established_iff, (fs_not_iff _).1, (fs_not_iff _).1]
  · rw [fs_and_eq_negated_iff, (fs_not_iff _).2, (fs_not_iff _).2]

end CnLaw.Semantics.CivilCommercial.CompanyLawPart2.CorporateBondsAndFinance
