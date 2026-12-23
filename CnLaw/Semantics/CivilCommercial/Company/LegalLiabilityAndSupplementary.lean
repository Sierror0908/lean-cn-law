import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国公司法》第250至266条：法律责任与附则（含第252条罚则倒挂、第256条罚基缺口与第265条50%边界双候选证明）

本模块对《中华人民共和国公司法》（2023年12月29日第二次修订，2024年7月1日起施行，`cn_03_007`）
第十四章（法律责任，第250至264条）与第十五章（附则，第265至266条）共 17 条条款建立纯内核三态语义模型、
精确整数分（1元 = 100分）行政罚款区间模型、精确公历施行与开业停业期限模型，并显性证出三项核心法律发现：

## 阅读导航与核心发现
1. **行政处罚、过错推定民事赔偿与民事优先原则（第250至264条）**：全部金额统一以整数分精确刻画，完整区分责令改正、
   一般/情节严重升级、公司罚款与直接负责主管人员/责任人员个人罚款及吊销营业执照：
   - **发现 A（第252条情节严重罚则算术倒挂断崖）**：第252条对虚假出资/未按期出资一般情形设“5万元以上20万元以下”罚款，
     而“情节严重的”改为“虚假出资或者未出资金额的5%以上15%以下”。全称证出：凡虚假/未出资金额满足 `15 * unpaidFen < 100 * 5_000_000`
     （即 `unpaidFen ≤ 33_333_333` 分 ≈ 33.33万元）时，**情节严重的法定最高罚款上限竟严格低于一般情形的法定最低罚款下限（5万元）**
     （如未出资20万元时，情节严重最高仅罚3万元 < 一般情形最低5万元）。
   - **发现 B（第256条清算虚假记载罚基缺口）**：第256条列举“隐匿财产、对资产负债表或者财产清单作虚假记载、未清偿债务前分配公司财产”
     三种违法行为，但罚款基数仅写“隐匿财产或者未清偿债务前分配公司财产金额的5%以上10%以下”，单纯对资产负债表或财产清单作虚假记载且
     无隐匿/提前分配金额时，公司比例罚款计算基数为0（留交法学复核定性为立法技术瑕疵或解释空白）。
   - 第260条采用 `Ymd.addMonthsClamped? 6` 精确刻画无正当理由超6个月未开业或停业连续6个月以上（依法办理歇业除外）；
   - 第263条以精确整数分刻画财产不足支付时民事赔偿优先于罚款、罚金。
2. **法定用语定义与施行日期过渡规则（第265至266条）**：
   - **发现 C（第265条第2项“控股股东”恰好50%字面边界缺口，双 `.unverified` `Interpretation.Candidate` + `DisagreeOn`）**：
     第265条第2项字面仅规定“超过百分之五十”及“虽然低于百分之五十，但……已足以对股东会的决议产生重大影响”，恰好持股或出资
     **等于百分之五十（`2 * holding = total ∧ 0 < total`）**落入“超过”与“低于”之间的字面真空！并列登记严格字面读法与体系包含读法，
     证出精确全称分歧域与非空真 `DisagreeOn` 反例。
   - 第266条以 `Ymd` 精确刻画 `2024-07-01` 施行时间边界（非法公历日期返回 `.undetermined`）与存量公司出资期限逐步调整及明显异常干预规则。
-/

namespace CnLaw.Semantics.CivilCommercial.CompanyLawPart2.LegalLiabilityAndSupplementary

open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.Interpretation CnLaw.TimePeriod

/-! ## 三值逻辑与金额常量通用引理 -/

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

/-- 精确整数分金额区间 `[minFen, maxFen]`（1万元 = 1,000,000分）。 -/
@[legal_auxiliary "精确整数分罚款上下限表示结构，不涉及独立法条判断"]
structure FenRange where
  minFen : Nat
  maxFen : Nat
  deriving DecidableEq, Repr

/-! ## 第250条：虚报注册资本、提交虚假材料或欺诈取得登记法律责任 -/

/-- 第250条登记欺诈事实输入（金额单位：分）。 -/
@[legal_model] structure Art250RegistrationFraudFacts where
  falseCapitalDeclaration : FactStatus
  falselyDeclaredCapitalFen : Nat
  falseDocumentsOrFraud : FactStatus
  circumstancesSerious : FactStatus
  proposedCompanyFineFen : Nat
  proposedResponsiblePersonFineFen : Nat
  deriving DecidableEq, Repr

/-- 第250条处罚触发与幅度合法性综合结果。 -/
@[legal_model] structure Art250Outcome where
  penaltyTriggered : FactStatus
  licenseRevocationTriggered : FactStatus
  companyFineWithinStatutoryRange : FactStatus
  responsiblePersonFineWithinStatutoryRange : FactStatus
  deriving DecidableEq, Repr

/-- 第250条全分支三态评估：
- 虚报注册资本：5%–15%（`5 * cap ≤ 100 * fine ∧ 100 * fine ≤ 15 * cap`）；
- 虚假材料或欺诈：5万元–200万元（`5_000_000 ≤ fine ≤ 200_000_000`）；
- 情节严重：吊销营业执照；
- 直接负责主管人员和其他直接责任人员：3万元–30万元（`3_000_000 ≤ fine ≤ 30_000_000`）。 -/
@[legal_model] def art250Evaluate (f : Art250RegistrationFraudFacts) : Art250Outcome :=
  let triggered := f.falseCapitalDeclaration.or f.falseDocumentsOrFraud
  let falseCapFineOk :=
    FactStatus.ofBool
      (decide (5 * f.falselyDeclaredCapitalFen ≤ 100 * f.proposedCompanyFineFen ∧
               100 * f.proposedCompanyFineFen ≤ 15 * f.falselyDeclaredCapitalFen))
  let falseDocFineOk :=
    FactStatus.ofBool
      (decide (5_000_000 ≤ f.proposedCompanyFineFen ∧ f.proposedCompanyFineFen ≤ 200_000_000))
  let compFineOk :=
    (f.falseCapitalDeclaration.and falseCapFineOk).or
    (f.falseDocumentsOrFraud.and falseDocFineOk)
  let personFineOk :=
    triggered.and
      (FactStatus.ofBool
        (decide (3_000_000 ≤ f.proposedResponsiblePersonFineFen ∧
                 f.proposedResponsiblePersonFineFen ≤ 30_000_000)))
  { penaltyTriggered := triggered
    licenseRevocationTriggered := triggered.and f.circumstancesSerious
    companyFineWithinStatutoryRange := compFineOk
    responsiblePersonFineWithinStatutoryRange := personFineOk }

@[legal_model] def art250Model : LegalModel (Art250RegistrationFraudFacts → Art250Outcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 250, "1"⟩,
     "违反本法规定，虚报注册资本、提交虚假材料或者采取其他欺诈手段隐瞒重要事实取得公司登记的，由公司登记机关责令改正，对虚报注册资本的公司，处以虚报注册资本金额百分之五以上百分之十五以下的罚款；对提交虚假材料或者采取其他欺诈手段隐瞒重要事实的公司，处以五万元以上二百万元以下的罚款；情节严重的，吊销营业执照；对直接负责的主管人员和其他直接责任人员处以三万元以上三十万元以下的罚款。"⟩
    "2023年修订将虚假材料/欺诈取得登记罚款上限由50万元提高至200万元，并新增直接责任人员3万至30万元个人罚款；虚报注册资本按5%至15%比例罚款，情节严重的吊销营业执照。"
    "全部比例罚款与定额罚款均以整数分精确校验。"
    art250Evaluate
    (externalFacts := ["是否虚报注册资本或提交虚假材料/欺诈、虚报金额、情节严重认定及拟罚款金额。"])

theorem art250_registration_fraud_full_iff (f : Art250RegistrationFraudFacts) :
    ((art250Evaluate f).penaltyTriggered = .established ↔
      f.falseCapitalDeclaration = .established ∨ f.falseDocumentsOrFraud = .established) ∧
    ((art250Evaluate f).penaltyTriggered = .negated ↔
      f.falseCapitalDeclaration = .negated ∧ f.falseDocumentsOrFraud = .negated) ∧
    ((art250Evaluate f).licenseRevocationTriggered = .established ↔
      (art250Evaluate f).penaltyTriggered = .established ∧ f.circumstancesSerious = .established) ∧
    ((art250Evaluate f).licenseRevocationTriggered = .negated ↔
      (art250Evaluate f).penaltyTriggered = .negated ∨ f.circumstancesSerious = .negated) ∧
    ((art250Evaluate f).companyFineWithinStatutoryRange = .established ↔
      (f.falseCapitalDeclaration = .established ∧
       5 * f.falselyDeclaredCapitalFen ≤ 100 * f.proposedCompanyFineFen ∧
       100 * f.proposedCompanyFineFen ≤ 15 * f.falselyDeclaredCapitalFen) ∨
      (f.falseDocumentsOrFraud = .established ∧
       5_000_000 ≤ f.proposedCompanyFineFen ∧ f.proposedCompanyFineFen ≤ 200_000_000)) ∧
    ((art250Evaluate f).companyFineWithinStatutoryRange = .negated ↔
      (f.falseCapitalDeclaration = .negated ∨
       ¬ (5 * f.falselyDeclaredCapitalFen ≤ 100 * f.proposedCompanyFineFen ∧
          100 * f.proposedCompanyFineFen ≤ 15 * f.falselyDeclaredCapitalFen)) ∧
      (f.falseDocumentsOrFraud = .negated ∨
       ¬ (5_000_000 ≤ f.proposedCompanyFineFen ∧ f.proposedCompanyFineFen ≤ 200_000_000))) ∧
    ((art250Evaluate f).responsiblePersonFineWithinStatutoryRange = .established ↔
      (art250Evaluate f).penaltyTriggered = .established ∧
      3_000_000 ≤ f.proposedResponsiblePersonFineFen ∧
      f.proposedResponsiblePersonFineFen ≤ 30_000_000) ∧
    ((art250Evaluate f).responsiblePersonFineWithinStatutoryRange = .negated ↔
      (art250Evaluate f).penaltyTriggered = .negated ∨
      ¬ (3_000_000 ≤ f.proposedResponsiblePersonFineFen ∧
         f.proposedResponsiblePersonFineFen ≤ 30_000_000)) := by
  unfold art250Evaluate
  refine ⟨fs_or_eq_established_iff _ _, FactStatus.or_eq_negated_iff _ _,
          FactStatus.and_eq_established_iff _ _, fs_and_eq_negated_iff _ _, ?_, ?_, ?_, ?_⟩
  · simp only [fs_or_eq_established_iff, FactStatus.and_eq_established_iff,
      (fs_ofBool_iff _).1, decide_eq_true_eq]
  · simp only [FactStatus.or_eq_negated_iff, fs_and_eq_negated_iff,
      (fs_ofBool_iff _).2, decide_eq_false_iff_not]
  · simp only [FactStatus.and_eq_established_iff, (fs_ofBool_iff _).1, decide_eq_true_eq]
  · simp only [fs_and_eq_negated_iff, (fs_ofBool_iff _).2, decide_eq_false_iff_not]

/-! ## 第251条：未依第40条公示或不如实公示信息法律责任（2023年新增） -/

/-- 第251条信息公示违规事实输入（金额单位：分）。 -/
@[legal_model] structure Art251DisclosurePenaltyFacts where
  failedOrUntruthfulArt40Disclosure : FactStatus
  circumstancesSerious : FactStatus
  proposedCompanyFineFen : Nat
  proposedResponsiblePersonFineFen : Nat
  deriving DecidableEq, Repr

/-- 第251条处罚与幅度合规结果。 -/
@[legal_model] structure Art251Outcome where
  orderCorrectionTriggered : FactStatus
  companyFineWithinStatutoryRange : FactStatus
  responsiblePersonFineApplicableAndInRange : FactStatus
  deriving DecidableEq, Repr

/-- 第251条三态评估：一般情形可处1万–5万元；情节严重处5万–20万元，且对直接负责人员处1万–10万元。 -/
@[legal_model] def art251Evaluate (f : Art251DisclosurePenaltyFacts) : Art251Outcome :=
  let ordinaryOk :=
    FactStatus.ofBool (decide (1_000_000 ≤ f.proposedCompanyFineFen ∧ f.proposedCompanyFineFen ≤ 5_000_000))
  let seriousOk :=
    FactStatus.ofBool (decide (5_000_000 ≤ f.proposedCompanyFineFen ∧ f.proposedCompanyFineFen ≤ 20_000_000))
  let compOk :=
    f.failedOrUntruthfulArt40Disclosure.and
      ((f.circumstancesSerious.not.and ordinaryOk).or (f.circumstancesSerious.and seriousOk))
  let personOk :=
    FactStatus.all
      [f.failedOrUntruthfulArt40Disclosure,
       f.circumstancesSerious,
       FactStatus.ofBool
         (decide (1_000_000 ≤ f.proposedResponsiblePersonFineFen ∧
                  f.proposedResponsiblePersonFineFen ≤ 10_000_000))]
  { orderCorrectionTriggered := f.failedOrUntruthfulArt40Disclosure
    companyFineWithinStatutoryRange := compOk
    responsiblePersonFineApplicableAndInRange := personOk }

@[legal_model] def art251Model : LegalModel (Art251DisclosurePenaltyFacts → Art251Outcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 251, "1"⟩,
     "公司未依照本法第四十条规定公示有关信息或者不如实公示有关信息的，由公司登记机关责令改正，可以处以一万元以上五万元以下的罚款。情节严重的，处以五万元以上二十万元以下的罚款；对直接负责的主管人员和其他直接责任人员处以一万元以上十万元以下的罚款。"⟩
    "未按第40条公示或不如实公示信息，责令改正并可处1万至5万元罚款；情节严重的处5万至20万元罚款，并处直接责任人员1万至10万元罚款。"
    "一般情形“可以”处以罚款，情节严重为必处且加罚直接责任人员。"
    art251Evaluate
    (externalFacts := ["第40条公示违规事实、情节严重认定及拟定公司与个人罚款数额。"])

theorem art251_disclosure_penalty_full_iff (f : Art251DisclosurePenaltyFacts) :
    (art251Evaluate f).orderCorrectionTriggered = f.failedOrUntruthfulArt40Disclosure ∧
    ((art251Evaluate f).companyFineWithinStatutoryRange = .established ↔
      f.failedOrUntruthfulArt40Disclosure = .established ∧
      ((f.circumstancesSerious = .negated ∧
        1_000_000 ≤ f.proposedCompanyFineFen ∧ f.proposedCompanyFineFen ≤ 5_000_000) ∨
       (f.circumstancesSerious = .established ∧
        5_000_000 ≤ f.proposedCompanyFineFen ∧ f.proposedCompanyFineFen ≤ 20_000_000))) ∧
    ((art251Evaluate f).companyFineWithinStatutoryRange = .negated ↔
      f.failedOrUntruthfulArt40Disclosure = .negated ∨
      ((f.circumstancesSerious = .established ∨
        ¬ (1_000_000 ≤ f.proposedCompanyFineFen ∧ f.proposedCompanyFineFen ≤ 5_000_000)) ∧
       (f.circumstancesSerious = .negated ∨
        ¬ (5_000_000 ≤ f.proposedCompanyFineFen ∧ f.proposedCompanyFineFen ≤ 20_000_000)))) ∧
    ((art251Evaluate f).responsiblePersonFineApplicableAndInRange = .established ↔
      f.failedOrUntruthfulArt40Disclosure = .established ∧
      f.circumstancesSerious = .established ∧
      1_000_000 ≤ f.proposedResponsiblePersonFineFen ∧
      f.proposedResponsiblePersonFineFen ≤ 10_000_000) ∧
    ((art251Evaluate f).responsiblePersonFineApplicableAndInRange = .negated ↔
      f.failedOrUntruthfulArt40Disclosure = .negated ∨
      f.circumstancesSerious = .negated ∨
      ¬ (1_000_000 ≤ f.proposedResponsiblePersonFineFen ∧
         f.proposedResponsiblePersonFineFen ≤ 10_000_000)) := by
  unfold art251Evaluate
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · simp only [FactStatus.and_eq_established_iff, fs_or_eq_established_iff,
      (fs_not_iff _).1, (fs_ofBool_iff _).1, decide_eq_true_eq]
  · simp only [fs_and_eq_negated_iff, FactStatus.or_eq_negated_iff,
      (fs_not_iff _).2, (fs_ofBool_iff _).2, decide_eq_false_iff_not]
  · simp only [FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, (fs_ofBool_iff _).1, decide_eq_true_eq]
  · simp only [fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, (fs_ofBool_iff _).2, decide_eq_false_iff_not]

/-! ## 第252条：虚假出资/未按期出资罚款与情节严重算术倒挂断崖证明 -/

/-- 第252条虚假出资或未按期出资事实输入（金额单位：分）。 -/
@[legal_model] structure Art252ContributionDefaultFacts where
  falseOrUnpaidOrLateContribution : FactStatus
  unpaidOrFalseAmountFen : Nat
  circumstancesSerious : FactStatus
  proposedFineFen : Nat
  proposedResponsiblePersonFineFen : Nat
  deriving DecidableEq, Repr

/-- 第252条法定罚款区间（一般：5万–20万元；情节严重：未出资金额5%–15%）。 -/
@[legal_model] def art252OrdinaryFineRange : FenRange := ⟨5_000_000, 20_000_000⟩

/-- 第252条情节严重比例罚款上下限（精确整除分界，供与一般档对比）。 -/
@[legal_model] def art252SeriousFineBounds (unpaidFen : Nat) : FenRange :=
  ⟨(5 * unpaidFen) / 100, (15 * unpaidFen) / 100⟩

/-- 第252条处罚合规结果。 -/
@[legal_model] structure Art252Outcome where
  penaltyTriggered : FactStatus
  fineWithinStatutoryRange : FactStatus
  responsiblePersonFineApplicableAndInRange : FactStatus
  deriving DecidableEq, Repr

/-- 第252条三态评估（严格按条文交叉相乘验证比例罚款）。 -/
@[legal_model] def art252Evaluate (f : Art252ContributionDefaultFacts) : Art252Outcome :=
  let ordinaryOk :=
    FactStatus.ofBool (decide (5_000_000 ≤ f.proposedFineFen ∧ f.proposedFineFen ≤ 20_000_000))
  let seriousOk :=
    FactStatus.ofBool
      (decide (5 * f.unpaidOrFalseAmountFen ≤ 100 * f.proposedFineFen ∧
               100 * f.proposedFineFen ≤ 15 * f.unpaidOrFalseAmountFen))
  { penaltyTriggered := f.falseOrUnpaidOrLateContribution
    fineWithinStatutoryRange :=
      f.falseOrUnpaidOrLateContribution.and
        ((f.circumstancesSerious.not.and ordinaryOk).or (f.circumstancesSerious.and seriousOk))
    responsiblePersonFineApplicableAndInRange :=
      FactStatus.all
        [f.falseOrUnpaidOrLateContribution,
         f.circumstancesSerious,
         FactStatus.ofBool
           (decide (1_000_000 ≤ f.proposedResponsiblePersonFineFen ∧
                    f.proposedResponsiblePersonFineFen ≤ 10_000_000))] }

@[legal_model] def art252Model : LegalModel (Art252ContributionDefaultFacts → Art252Outcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 252, "1"⟩,
     "公司的发起人、股东虚假出资，未交付或者未按期交付作为出资的货币或者非货币财产的，由公司登记机关责令改正，可以处以五万元以上二十万元以下的罚款；情节严重的，处以虚假出资或者未出资金额百分之五以上百分之十五以下的罚款；对直接负责的主管人员和其他直接责任人员处以一万元以上十万元以下的罚款。"⟩
    "发起人、股东虚假出资或未按期交付出资的，一般可处5万至20万元罚款；情节严重的处虚假或未出资金额5%至15%罚款并对直接责任人员处1万至10万元罚款。"
    "当虚假或未出资金额不超过333,333.33元（33,333,333分）时，情节严重15%法定最高罚款严格低于一般情形5万元法定最低罚款，构成显性算术倒挂断崖（待法学复核定性）。"
    art252Evaluate
    (externalFacts := ["虚假或未按期出资事实与金额、情节严重认定及拟罚款金额。"])

@[legal_model] def art252OrdinaryFineRangeModel : LegalModel FenRange :=
  art252Model.withExpected art252OrdinaryFineRange
    "第252条一般情形法定罚款幅度为5万元（5,000,000分）以上20万元（20,000,000分）以下。"
    "用于与情节严重比例罚款上下限作精确算术对照。"

@[legal_model] def art252SeriousFineBoundsModel : LegalModel (Nat → FenRange) :=
  art252Model.withExpected art252SeriousFineBounds
    "第252条情节严重情形法定罚款幅度为虚假出资或未出资金额的5%以上15%以下。"
    "以整数分精确下取整刻画情节严重法定罚款区间。"

theorem art252_contribution_default_full_iff (f : Art252ContributionDefaultFacts) :
    (art252Evaluate f).penaltyTriggered = f.falseOrUnpaidOrLateContribution ∧
    ((art252Evaluate f).fineWithinStatutoryRange = .established ↔
      f.falseOrUnpaidOrLateContribution = .established ∧
      ((f.circumstancesSerious = .negated ∧
        5_000_000 ≤ f.proposedFineFen ∧ f.proposedFineFen ≤ 20_000_000) ∨
       (f.circumstancesSerious = .established ∧
        5 * f.unpaidOrFalseAmountFen ≤ 100 * f.proposedFineFen ∧
        100 * f.proposedFineFen ≤ 15 * f.unpaidOrFalseAmountFen))) ∧
    ((art252Evaluate f).fineWithinStatutoryRange = .negated ↔
      f.falseOrUnpaidOrLateContribution = .negated ∨
      ((f.circumstancesSerious = .established ∨
        ¬ (5_000_000 ≤ f.proposedFineFen ∧ f.proposedFineFen ≤ 20_000_000)) ∧
       (f.circumstancesSerious = .negated ∨
        ¬ (5 * f.unpaidOrFalseAmountFen ≤ 100 * f.proposedFineFen ∧
           100 * f.proposedFineFen ≤ 15 * f.unpaidOrFalseAmountFen)))) ∧
    ((art252Evaluate f).responsiblePersonFineApplicableAndInRange = .established ↔
      f.falseOrUnpaidOrLateContribution = .established ∧
      f.circumstancesSerious = .established ∧
      1_000_000 ≤ f.proposedResponsiblePersonFineFen ∧
      f.proposedResponsiblePersonFineFen ≤ 10_000_000) ∧
    ((art252Evaluate f).responsiblePersonFineApplicableAndInRange = .negated ↔
      f.falseOrUnpaidOrLateContribution = .negated ∨
      f.circumstancesSerious = .negated ∨
      ¬ (1_000_000 ≤ f.proposedResponsiblePersonFineFen ∧
         f.proposedResponsiblePersonFineFen ≤ 10_000_000)) := by
  unfold art252Evaluate
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · simp only [FactStatus.and_eq_established_iff, fs_or_eq_established_iff,
      (fs_not_iff _).1, (fs_ofBool_iff _).1, decide_eq_true_eq]
  · simp only [fs_and_eq_negated_iff, FactStatus.or_eq_negated_iff,
      (fs_not_iff _).2, (fs_ofBool_iff _).2, decide_eq_false_iff_not]
  · simp only [FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, (fs_ofBool_iff _).1, decide_eq_true_eq]
  · simp only [fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, (fs_ofBool_iff _).2, decide_eq_false_iff_not]

/-- **发现 A（第252条罚则算术倒挂断崖全称定理）**：
当虚假/未出资金额 `unpaidFen ≤ 33_333_333` 分（约33.33万元）时，情节严重法定最高罚款（15%）严格低于一般情形法定最低罚款（5万元 = 5,000,000分），
即存在严格区间倒挂：`art252SeriousFineBounds.maxFen < art252OrdinaryFineRange.minFen`！ -/
theorem art252_serious_penalty_inversion_cliff (unpaidFen : Nat) :
    (15 * unpaidFen < 100 * art252OrdinaryFineRange.minFen ↔ unpaidFen ≤ 33_333_333) ∧
    (unpaidFen ≤ 33_333_333 →
      (art252SeriousFineBounds unpaidFen).maxFen < art252OrdinaryFineRange.minFen) := by
  unfold art252OrdinaryFineRange art252SeriousFineBounds
  dsimp only
  omega

/-- 第252条算术倒挂具体反例见证：未出资20万元（20,000,000分）时，情节严重最高仅罚3万元（3,000,000分），严格低于一般情形最低5万元（5,000,000分）。 -/
theorem art252_inversion_concrete_witness :
    let unpaid : Nat := 20_000_000
    (art252SeriousFineBounds unpaid).maxFen = 3_000_000 ∧
    art252OrdinaryFineRange.minFen = 5_000_000 ∧
    (art252SeriousFineBounds unpaid).maxFen < art252OrdinaryFineRange.minFen := by
  decide

/-! ## 第253条至第255条：抽逃出资、财会违法与未通知公告债权人罚款 -/

/-- 第253条抽逃出资处罚事实输入（金额单位：分）。 -/
@[legal_model] structure Art253CapitalFlightFacts where
  withdrewContributionAfterEstablishment : FactStatus
  withdrawnAmountFen : Nat
  proposedFineFen : Nat
  proposedResponsiblePersonFineFen : Nat
  deriving DecidableEq, Repr

/-- 第253条处罚结果。 -/
@[legal_model] structure Art253Outcome where
  penaltyTriggered : FactStatus
  finesWithinStatutoryRange : FactStatus
  deriving DecidableEq, Repr

/-- 第253条三态评估（5%–15%抽逃金额 + 直接责任人员3万–30万元）。 -/
@[legal_model] def art253Evaluate (f : Art253CapitalFlightFacts) : Art253Outcome :=
  { penaltyTriggered := f.withdrewContributionAfterEstablishment
    finesWithinStatutoryRange :=
      FactStatus.all
        [f.withdrewContributionAfterEstablishment,
         FactStatus.ofBool
           (decide (5 * f.withdrawnAmountFen ≤ 100 * f.proposedFineFen ∧
                    100 * f.proposedFineFen ≤ 15 * f.withdrawnAmountFen)),
         FactStatus.ofBool
           (decide (3_000_000 ≤ f.proposedResponsiblePersonFineFen ∧
                    f.proposedResponsiblePersonFineFen ≤ 30_000_000))] }

@[legal_model] def art253Model : LegalModel (Art253CapitalFlightFacts → Art253Outcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 253, "1"⟩,
     "公司的发起人、股东在公司成立后，抽逃其出资的，由公司登记机关责令改正，处以所抽逃出资金额百分之五以上百分之十五以下的罚款；对直接负责的主管人员和其他直接责任人员处以三万元以上三十万元以下的罚款。"⟩
    "公司成立后抽逃出资的，由登记机关责令改正，处所抽逃出资金额5%至15%罚款，并对直接责任人员处3万至30万元罚款。"
    "2023年修订新增直接责任人员3万至30万元个人罚款。"
    art253Evaluate
    (externalFacts := ["抽逃出资事实与金额及拟处公司与个人罚款数额。"])

theorem art253_capital_flight_full_iff (f : Art253CapitalFlightFacts) :
    (art253Evaluate f).penaltyTriggered = f.withdrewContributionAfterEstablishment ∧
    ((art253Evaluate f).finesWithinStatutoryRange = .established ↔
      f.withdrewContributionAfterEstablishment = .established ∧
      5 * f.withdrawnAmountFen ≤ 100 * f.proposedFineFen ∧
      100 * f.proposedFineFen ≤ 15 * f.withdrawnAmountFen ∧
      3_000_000 ≤ f.proposedResponsiblePersonFineFen ∧
      f.proposedResponsiblePersonFineFen ≤ 30_000_000) ∧
    ((art253Evaluate f).finesWithinStatutoryRange = .negated ↔
      f.withdrewContributionAfterEstablishment = .negated ∨
      ¬ (5 * f.withdrawnAmountFen ≤ 100 * f.proposedFineFen ∧
         100 * f.proposedFineFen ≤ 15 * f.withdrawnAmountFen) ∨
      ¬ (3_000_000 ≤ f.proposedResponsiblePersonFineFen ∧
         f.proposedResponsiblePersonFineFen ≤ 30_000_000)) := by
  unfold art253Evaluate
  refine ⟨rfl, ?_, ?_⟩
  · simp only [FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, (fs_ofBool_iff _).1, decide_eq_true_eq, and_assoc]
  · simp only [fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, (fs_ofBool_iff _).2, decide_eq_false_iff_not]

/-- 第254条另立账簿或虚假财务报告事实输入。 -/
@[legal_model] structure Art254AccountingOffenseFacts where
  keptOffBookAccounts : FactStatus
  providedFalseOrMateriallyOmittingReport : FactStatus
  deriving DecidableEq, Repr

/-- 第254条由县级以上人民政府财政部门依《会计法》处罚触发三态判定。 -/
@[legal_model] def art254FinanceDeptPenaltyTriggered (f : Art254AccountingOffenseFacts) : FactStatus :=
  f.keptOffBookAccounts.or f.providedFalseOrMateriallyOmittingReport

@[legal_model] def art254Model : LegalModel (Art254AccountingOffenseFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 254, "1"⟩,
     "有下列行为之一的，由县级以上人民政府财政部门依照《中华人民共和国会计法》等法律、行政法规的规定处罚："⟩
    "另立会计账簿或提供存在虚假记载/隐瞒重要事实财务会计报告的，由县级以上人民政府财政部门依照《会计法》等处罚。"
    "2023年修订将旧法第201、202条合并并统一执法主体为县级以上人民政府财政部门、处罚依据转致《会计法》。"
    art254FinanceDeptPenaltyTriggered
    (supporting :=
      [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 254, "1.1"⟩,
        "（一）在法定的会计账簿以外另立会计账簿；"⟩ "第254条第1款第1项。",
       .related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 254, "1.2"⟩,
        "（二）提供存在虚假记载或者隐瞒重要事实的财务会计报告。"⟩ "第254条第1款第2项。"])
    (externalFacts := ["是否存在另立会计账簿或提供虚假/隐瞒重要事实财务会计报告行为。"])

theorem art254_accounting_offense_iff (f : Art254AccountingOffenseFacts) :
    (art254FinanceDeptPenaltyTriggered f = .established ↔
      f.keptOffBookAccounts = .established ∨
      f.providedFalseOrMateriallyOmittingReport = .established) ∧
    (art254FinanceDeptPenaltyTriggered f = .negated ↔
      f.keptOffBookAccounts = .negated ∧
      f.providedFalseOrMateriallyOmittingReport = .negated) := by
  unfold art254FinanceDeptPenaltyTriggered
  exact ⟨fs_or_eq_established_iff _ _, FactStatus.or_eq_negated_iff _ _⟩

/-- 第255条合并/分立/减资/清算未依法通知或公告债权人事实输入（金额单位：分）。 -/
@[legal_model] structure Art255CreditorNoticeOffenseFacts where
  inMergerDivisionReductionOrLiquidation : FactStatus
  failedStatutoryCreditorNoticeOrAnnouncement : FactStatus
  proposedCompanyFineFen : Nat
  deriving DecidableEq, Repr

/-- 第255条处罚与幅度合规结果。 -/
@[legal_model] structure Art255Outcome where
  penaltyTriggered : FactStatus
  fineWithinStatutoryRange : FactStatus
  deriving DecidableEq, Repr

/-- 第255条三态评估（责令改正 + 1万–10万元罚款）。 -/
@[legal_model] def art255Evaluate (f : Art255CreditorNoticeOffenseFacts) : Art255Outcome :=
  let trig := f.inMergerDivisionReductionOrLiquidation.and f.failedStatutoryCreditorNoticeOrAnnouncement
  { penaltyTriggered := trig
    fineWithinStatutoryRange :=
      trig.and (FactStatus.ofBool (decide (1_000_000 ≤ f.proposedCompanyFineFen ∧ f.proposedCompanyFineFen ≤ 10_000_000))) }

@[legal_model] def art255Model : LegalModel (Art255CreditorNoticeOffenseFacts → Art255Outcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 255, "1"⟩,
     "公司在合并、分立、减少注册资本或者进行清算时，不依照本法规定通知或者公告债权人的，由公司登记机关责令改正，对公司处以一万元以上十万元以下的罚款。"⟩
    "在合并、分立、减资或清算中违反法定债权人通知或公告义务的，由登记机关责令改正并对公司处1万至10万元罚款。"
    "衔接第220、222、224、225、235条通知公告程序。"
    art255Evaluate
    (externalFacts := ["是否处于四类程序、是否违反通知公告规定及拟罚款金额。"])

theorem art255_creditor_notice_offense_full_iff (f : Art255CreditorNoticeOffenseFacts) :
    ((art255Evaluate f).penaltyTriggered = .established ↔
      f.inMergerDivisionReductionOrLiquidation = .established ∧
      f.failedStatutoryCreditorNoticeOrAnnouncement = .established) ∧
    ((art255Evaluate f).penaltyTriggered = .negated ↔
      f.inMergerDivisionReductionOrLiquidation = .negated ∨
      f.failedStatutoryCreditorNoticeOrAnnouncement = .negated) ∧
    ((art255Evaluate f).fineWithinStatutoryRange = .established ↔
      (art255Evaluate f).penaltyTriggered = .established ∧
      1_000_000 ≤ f.proposedCompanyFineFen ∧ f.proposedCompanyFineFen ≤ 10_000_000) ∧
    ((art255Evaluate f).fineWithinStatutoryRange = .negated ↔
      (art255Evaluate f).penaltyTriggered = .negated ∨
      ¬ (1_000_000 ≤ f.proposedCompanyFineFen ∧ f.proposedCompanyFineFen ≤ 10_000_000)) := by
  unfold art255Evaluate
  refine ⟨FactStatus.and_eq_established_iff _ _, fs_and_eq_negated_iff _ _, ?_, ?_⟩
  · simp only [FactStatus.and_eq_established_iff, (fs_ofBool_iff _).1, decide_eq_true_eq, and_assoc]
  · simp only [fs_and_eq_negated_iff, (fs_ofBool_iff _).2, decide_eq_false_iff_not]

/-! ## 第256条：清算违法罚款（含单纯虚假记载无比例罚基缺口证明） -/

/-- 第256条清算违法行为事实输入（金额单位：分）。 -/
@[legal_model] structure Art256LiquidationOffenseFacts where
  inLiquidation : FactStatus
  concealedProperty : FactStatus
  falsifiedBalanceSheetOrInventory : FactStatus
  distributedBeforeDebtSettlement : FactStatus
  concealedOrPrematurelyDistributedFen : Nat
  proposedCompanyFineFen : Nat
  proposedResponsiblePersonFineFen : Nat
  deriving DecidableEq, Repr

/-- 第256条处罚触发、公司比例罚基与个人罚款结果。 -/
@[legal_model] structure Art256Outcome where
  offenseTriggered : FactStatus
  companyFineHasPositiveBase : Bool
  companyFineWithinStatutoryRange : FactStatus
  responsiblePersonFineWithinStatutoryRange : FactStatus
  deriving DecidableEq, Repr

/-- 第256条三态评估（公司罚款为“隐匿财产或者未清偿债务前分配公司财产金额”的5%–10%；直接责任人员1万–10万元）。 -/
@[legal_model] def art256Evaluate (f : Art256LiquidationOffenseFacts) : Art256Outcome :=
  let act := (f.concealedProperty.or f.falsifiedBalanceSheetOrInventory).or f.distributedBeforeDebtSettlement
  let trig := f.inLiquidation.and act
  { offenseTriggered := trig
    companyFineHasPositiveBase := decide (0 < f.concealedOrPrematurelyDistributedFen)
    companyFineWithinStatutoryRange :=
      trig.and
        (FactStatus.ofBool
          (decide (5 * f.concealedOrPrematurelyDistributedFen ≤ 100 * f.proposedCompanyFineFen ∧
                   100 * f.proposedCompanyFineFen ≤ 10 * f.concealedOrPrematurelyDistributedFen)))
    responsiblePersonFineWithinStatutoryRange :=
      trig.and
        (FactStatus.ofBool
          (decide (1_000_000 ≤ f.proposedResponsiblePersonFineFen ∧
                   f.proposedResponsiblePersonFineFen ≤ 10_000_000))) }

@[legal_model] def art256Model : LegalModel (Art256LiquidationOffenseFacts → Art256Outcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 256, "1"⟩,
     "公司在进行清算时，隐匿财产，对资产负债表或者财产清单作虚假记载，或者在未清偿债务前分配公司财产的，由公司登记机关责令改正，对公司处以隐匿财产或者未清偿债务前分配公司财产金额百分之五以上百分之十以下的罚款；对直接负责的主管人员和其他直接责任人员处以一万元以上十万元以下的罚款。"⟩
    "清算中隐匿财产、虚假记载资产负债表或财产清单、未清偿债务前分配财产的，责令改正并对直接责任人员处1万至10万元罚款，对公司处隐匿或提前分配金额5%至10%罚款。"
    "条文构成要件列举三种行为，但公司罚款基数未涵盖单纯“对资产负债表或者财产清单作虚假记载”且无隐匿/提前分配金额的情形，构成显性文本罚基缺口（待法学复核）。"
    art256Evaluate
    (externalFacts := ["清算状态、三项违法行为、隐匿或提前分配金额及拟罚款金额。"])

theorem art256_liquidation_offense_full_iff (f : Art256LiquidationOffenseFacts) :
    ((art256Evaluate f).offenseTriggered = .established ↔
      f.inLiquidation = .established ∧
      (f.concealedProperty = .established ∨
       f.falsifiedBalanceSheetOrInventory = .established ∨
       f.distributedBeforeDebtSettlement = .established)) ∧
    ((art256Evaluate f).offenseTriggered = .negated ↔
      f.inLiquidation = .negated ∨
      (f.concealedProperty = .negated ∧
       f.falsifiedBalanceSheetOrInventory = .negated ∧
       f.distributedBeforeDebtSettlement = .negated)) ∧
    ((art256Evaluate f).companyFineHasPositiveBase = true ↔
      0 < f.concealedOrPrematurelyDistributedFen) ∧
    ((art256Evaluate f).companyFineWithinStatutoryRange = .established ↔
      (art256Evaluate f).offenseTriggered = .established ∧
      5 * f.concealedOrPrematurelyDistributedFen ≤ 100 * f.proposedCompanyFineFen ∧
      100 * f.proposedCompanyFineFen ≤ 10 * f.concealedOrPrematurelyDistributedFen) ∧
    ((art256Evaluate f).companyFineWithinStatutoryRange = .negated ↔
      (art256Evaluate f).offenseTriggered = .negated ∨
      ¬ (5 * f.concealedOrPrematurelyDistributedFen ≤ 100 * f.proposedCompanyFineFen ∧
         100 * f.proposedCompanyFineFen ≤ 10 * f.concealedOrPrematurelyDistributedFen)) ∧
    ((art256Evaluate f).responsiblePersonFineWithinStatutoryRange = .established ↔
      (art256Evaluate f).offenseTriggered = .established ∧
      1_000_000 ≤ f.proposedResponsiblePersonFineFen ∧
      f.proposedResponsiblePersonFineFen ≤ 10_000_000) ∧
    ((art256Evaluate f).responsiblePersonFineWithinStatutoryRange = .negated ↔
      (art256Evaluate f).offenseTriggered = .negated ∨
      ¬ (1_000_000 ≤ f.proposedResponsiblePersonFineFen ∧
         f.proposedResponsiblePersonFineFen ≤ 10_000_000)) := by
  unfold art256Evaluate
  refine ⟨?_, ?_, by simp, ?_, ?_, ?_, ?_⟩
  · simp only [FactStatus.and_eq_established_iff, fs_or_eq_established_iff, or_assoc]
  · simp only [fs_and_eq_negated_iff, FactStatus.or_eq_negated_iff, and_assoc]
  · simp only [FactStatus.and_eq_established_iff, (fs_ofBool_iff _).1, decide_eq_true_eq]
  · simp only [fs_and_eq_negated_iff, (fs_ofBool_iff _).2, decide_eq_false_iff_not]
  · simp only [FactStatus.and_eq_established_iff, (fs_ofBool_iff _).1, decide_eq_true_eq]
  · simp only [fs_and_eq_negated_iff, (fs_ofBool_iff _).2, decide_eq_false_iff_not]

/-- **发现 B（第256条单纯虚假记载罚基缺口定理）**：
清算中仅对资产负债表或财产清单作虚假记载、而无隐匿财产与提前分配金额（`concealedOrPrematurelyDistributedFen = 0`）时，
虽触发第256条违法构成要件及直接责任人员个人罚款，但对公司法定比例罚款仅允许0元（任何正金额公司罚款均无法落在法定比例区间内）。 -/
theorem art256_standalone_false_record_zero_company_fine_base (positiveFine : Nat)
    (hpos : 0 < positiveFine) :
    let f : Art256LiquidationOffenseFacts :=
      ⟨.established, .negated, .established, .negated, 0, positiveFine, 5_000_000⟩
    (art256Evaluate f).offenseTriggered = .established ∧
    (art256Evaluate f).companyFineHasPositiveBase = false ∧
    (art256Evaluate f).companyFineWithinStatutoryRange = .negated ∧
    (art256Evaluate f).responsiblePersonFineWithinStatutoryRange = .established := by
  unfold art256Evaluate
  refine ⟨by simp [FactStatus.and, FactStatus.or], by simp, ?_, by simp [FactStatus.ofBool, FactStatus.and, FactStatus.or]⟩
  have hzero : 100 * positiveFine ≠ 0 := by omega
  simp [FactStatus.ofBool, FactStatus.and, FactStatus.or, hzero]

/-! ## 第257条至第259条：中介机构过错推定赔偿、登记机关政务处分与冒用公司名义 -/

/-- 第257条评估/验资/验证机构行政处罚与过错推定赔偿事实输入（金额单位：分）。 -/
@[legal_model] structure Art257IntermediaryLiabilityFacts where
  providedFalseOrMateriallyOmittingReport : FactStatus
  causedCreditorLossFromFalseReport : FactStatus
  provedNoFault : FactStatus
  falselyCertifiedAmountFen : Nat
  claimedDamagesFen : Nat
  deriving DecidableEq, Repr

/-- 第257条行政处罚触发与民事赔偿（上限为不实金额范围）结果。 -/
@[legal_model] structure Art257Outcome where
  adminPenaltyTriggered : FactStatus
  civilDamagesLiableWithinCap : FactStatus
  deriving DecidableEq, Repr

/-- 第257条三态评估（除能证明自己没有过错外，在评估或证明不实金额范围内承担赔偿责任）。 -/
@[legal_model] def art257Evaluate (f : Art257IntermediaryLiabilityFacts) : Art257Outcome :=
  { adminPenaltyTriggered := f.providedFalseOrMateriallyOmittingReport
    civilDamagesLiableWithinCap :=
      FactStatus.all
        [f.providedFalseOrMateriallyOmittingReport,
         f.causedCreditorLossFromFalseReport,
         f.provedNoFault.not,
         FactStatus.ofBool (decide (f.claimedDamagesFen ≤ f.falselyCertifiedAmountFen))] }

@[legal_model] def art257Model : LegalModel (Art257IntermediaryLiabilityFacts → Art257Outcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 257, "1"⟩,
     "承担资产评估、验资或者验证的机构提供虚假材料或者提供有重大遗漏的报告的，由有关部门依照《中华人民共和国资产评估法》、《中华人民共和国注册会计师法》等法律、行政法规的规定处罚。"⟩
    "中介机构提供虚假或重大遗漏报告依《资产评估法》《注册会计师法》受处罚；给公司债权人造成损失的实行过错推定（不能证明自己无过错即担责），赔偿以评估或证明不实金额为上限。"
    "对民事赔偿上限以精确整数分 `claimedDamagesFen ≤ falselyCertifiedAmountFen` 刻画。"
    art257Evaluate
    (supporting :=
      [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 257, "2"⟩,
        "承担资产评估、验资或者验证的机构因其出具的评估结果、验资或者验证证明不实，给公司债权人造成损失的，除能够证明自己没有过错的外，在其评估或者证明不实的金额范围内承担赔偿责任。"⟩
        "第257条第2款确立过错推定与不实金额上限赔偿责任。"])
    (externalFacts := ["报告不实或重大遗漏事实、债权人损失、无过错举证及不实金额与索赔额。"])

theorem art257_intermediary_liability_full_iff (f : Art257IntermediaryLiabilityFacts) :
    (art257Evaluate f).adminPenaltyTriggered = f.providedFalseOrMateriallyOmittingReport ∧
    ((art257Evaluate f).civilDamagesLiableWithinCap = .established ↔
      f.providedFalseOrMateriallyOmittingReport = .established ∧
      f.causedCreditorLossFromFalseReport = .established ∧
      f.provedNoFault = .negated ∧
      f.claimedDamagesFen ≤ f.falselyCertifiedAmountFen) ∧
    ((art257Evaluate f).civilDamagesLiableWithinCap = .negated ↔
      f.providedFalseOrMateriallyOmittingReport = .negated ∨
      f.causedCreditorLossFromFalseReport = .negated ∨
      f.provedNoFault = .established ∨
      f.falselyCertifiedAmountFen < f.claimedDamagesFen) := by
  unfold art257Evaluate
  refine ⟨rfl, ?_, ?_⟩
  · simp only [FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, (fs_not_iff _).1, (fs_ofBool_iff _).1, decide_eq_true_eq]
  · simp only [fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, (fs_not_iff _).2, (fs_ofBool_iff _).2,
      decide_eq_false_iff_not, Nat.not_le]

/-- 第258条公司登记机关履职不当政务处分事实输入。 -/
@[legal_model] structure Art258RegistryMisconductFacts where
  failedDutyOrPerformedImproperlyViolatingLaw : FactStatus
  isResponsibleLeaderOrDirectStaff : FactStatus
  deriving DecidableEq, Repr

/-- 第258条依法给予政务处分三态判定。 -/
@[legal_model] def art258SanctionTriggered (f : Art258RegistryMisconductFacts) : FactStatus :=
  f.failedDutyOrPerformedImproperlyViolatingLaw.and f.isResponsibleLeaderOrDirectStaff

@[legal_model] def art258Model : LegalModel (Art258RegistryMisconductFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 258, "1"⟩,
     "公司登记机关违反法律、行政法规规定未履行职责或者履行职责不当的，对负有责任的领导人员和直接责任人员依法给予政务处分。"⟩
    "公司登记机关违法未履职或履职不当的，对负有责任的领导人员和直接责任人员依法给予政务处分。"
    "2023年修订与《公职人员政务处分法》衔接，将旧法“行政处分”更新为“政务处分”。"
    art258SanctionTriggered
    (externalFacts := ["登记机关违法未履职或不当履职事实及责任人员认定。"])

theorem art258_registry_misconduct_iff (f : Art258RegistryMisconductFacts) :
    (art258SanctionTriggered f = .established ↔
      f.failedDutyOrPerformedImproperlyViolatingLaw = .established ∧
      f.isResponsibleLeaderOrDirectStaff = .established) ∧
    (art258SanctionTriggered f = .negated ↔
      f.failedDutyOrPerformedImproperlyViolatingLaw = .negated ∨
      f.isResponsibleLeaderOrDirectStaff = .negated) := by
  unfold art258SanctionTriggered
  exact ⟨FactStatus.and_eq_established_iff _ _, fs_and_eq_negated_iff _ _⟩

/-- 第259条冒用公司或分公司名义事实输入（金额单位：分）。 -/
@[legal_model] structure Art259ImpersonationFacts where
  notLawfullyRegisteredAsCompanyOrBranch : FactStatus
  impersonatedCompanyOrBranchName : FactStatus
  proposedFineFen : Nat
  deriving DecidableEq, Repr

/-- 第259条取缔责令改正与最高10万元罚款结果。 -/
@[legal_model] structure Art259Outcome where
  enforcementTriggered : FactStatus
  fineWithinStatutoryCap : FactStatus
  deriving DecidableEq, Repr

/-- 第259条三态评估（责令改正或取缔，可并处10万元以下罚款）。 -/
@[legal_model] def art259Evaluate (f : Art259ImpersonationFacts) : Art259Outcome :=
  let trig := f.notLawfullyRegisteredAsCompanyOrBranch.and f.impersonatedCompanyOrBranchName
  { enforcementTriggered := trig
    fineWithinStatutoryCap := trig.and (FactStatus.ofBool (decide (f.proposedFineFen ≤ 10_000_000))) }

@[legal_model] def art259Model : LegalModel (Art259ImpersonationFacts → Art259Outcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 259, "1"⟩,
     "未依法登记为有限责任公司或者股份有限公司，而冒用有限责任公司或者股份有限公司名义的，或者未依法登记为有限责任公司或者股份有限公司的分公司，而冒用有限责任公司或者股份有限公司的分公司名义的，由公司登记机关责令改正或者予以取缔，可以并处十万元以下的罚款。"⟩
    "未依法登记而冒用公司或分公司名义的，由公司登记机关责令改正或取缔，可并处10万元以下罚款。"
    "罚款上限精确为 `10_000_000` 分。"
    art259Evaluate
    (externalFacts := ["未依法登记状态、冒用名义事实及拟并处罚款金额。"])

theorem art259_impersonation_full_iff (f : Art259ImpersonationFacts) :
    ((art259Evaluate f).enforcementTriggered = .established ↔
      f.notLawfullyRegisteredAsCompanyOrBranch = .established ∧
      f.impersonatedCompanyOrBranchName = .established) ∧
    ((art259Evaluate f).enforcementTriggered = .negated ↔
      f.notLawfullyRegisteredAsCompanyOrBranch = .negated ∨
      f.impersonatedCompanyOrBranchName = .negated) ∧
    ((art259Evaluate f).fineWithinStatutoryCap = .established ↔
      (art259Evaluate f).enforcementTriggered = .established ∧ f.proposedFineFen ≤ 10_000_000) ∧
    ((art259Evaluate f).fineWithinStatutoryCap = .negated ↔
      (art259Evaluate f).enforcementTriggered = .negated ∨ 10_000_000 < f.proposedFineFen) := by
  unfold art259Evaluate
  refine ⟨FactStatus.and_eq_established_iff _ _, fs_and_eq_negated_iff _ _, ?_, ?_⟩
  · simp only [FactStatus.and_eq_established_iff, (fs_ofBool_iff _).1, decide_eq_true_eq]
  · simp only [fs_and_eq_negated_iff, (fs_ofBool_iff _).2, decide_eq_false_iff_not, Nat.not_le]

/-! ## 第260条：6个月未开业或停业吊销执照（精确公历及歇业例外）与逾期未变更登记罚款 -/

/-- 第260条第1款精确公历6个月判断（`strict = true` 对应“超过六个月未开业”即 `threshold < checkDate`；`strict = false` 对应“连续六个月以上”即 `threshold ≤ checkDate`）。 -/
@[legal_model] def art260SixMonthThreshold (anchorDate checkDate : Ymd) (strict : Bool) : FactStatus :=
  if !anchorDate.valid || !checkDate.valid then .undetermined
  else
    match anchorDate.addMonthsClamped? 6 with
    | none => .undetermined
    | some threshold =>
        FactStatus.ofBool (if strict then threshold.lt checkDate else threshold.le checkDate)

/-- 第260条未开业停业与未办理变更登记事实输入（金额单位：分）。 -/
@[legal_model] structure Art260DormancyAndChangeFacts where
  checkDate : Ymd
  neverCommencedWithoutJustifiedReason : FactStatus
  establishmentDate : Ymd
  voluntarilyCeasedBusiness : FactStatus
  cessationStartDate : Ymd
  filedLawfulSuspensionOfBusiness : FactStatus
  failedChangeRegistrationAndOverdue : FactStatus
  proposedChangeFineFen : Nat
  deriving DecidableEq, Repr

/-- 第260条吊销执照触发与逾期变更登记罚款结果。 -/
@[legal_model] structure Art260Outcome where
  revocationPermitted : FactStatus
  changeRegistrationFineInRange : FactStatus
  deriving DecidableEq, Repr

/-- 第260条全分支三态评估（准确区分“超过六个月”严格大于与“连续六个月以上”大于等于，以及2023年新增“依法办理歇业”例外）。 -/
@[legal_model] def art260Evaluate (f : Art260DormancyAndChangeFacts) : Art260Outcome :=
  let nonStart :=
    f.neverCommencedWithoutJustifiedReason.and
      (art260SixMonthThreshold f.establishmentDate f.checkDate true)
  let cessation :=
    f.voluntarilyCeasedBusiness.and
      (art260SixMonthThreshold f.cessationStartDate f.checkDate false)
  { revocationPermitted := (nonStart.or cessation).and f.filedLawfulSuspensionOfBusiness.not
    changeRegistrationFineInRange :=
      f.failedChangeRegistrationAndOverdue.and
        (FactStatus.ofBool (decide (1_000_000 ≤ f.proposedChangeFineFen ∧ f.proposedChangeFineFen ≤ 10_000_000))) }

@[legal_model] def art260Model : LegalModel (Art260DormancyAndChangeFacts → Art260Outcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 260, "1"⟩,
     "公司成立后无正当理由超过六个月未开业的，或者开业后自行停业连续六个月以上的，公司登记机关可以吊销营业执照，但公司依法办理歇业的除外。"⟩
    "无正当理由超过6个月未开业或开业后自行停业连续6个月以上的，登记机关可吊销营业执照，但依法办理歇业的除外；登记事项变更未依法办理变更登记且逾期不登记的处1万至10万元罚款。"
    "精确区分“超过六个月”（严格大于 `threshold.lt check`）与“连续六个月以上”（含届满日 `threshold.le check`），全部使用 `Ymd.addMonthsClamped? 6` 精确公历计算。"
    art260Evaluate
    (supporting :=
      [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 260, "2"⟩,
        "公司登记事项发生变更时，未依照本法规定办理有关变更登记的，由公司登记机关责令限期登记；逾期不登记的，处以一万元以上十万元以下的罚款。"⟩
        "第260条第2款规定逾期未变更登记1万至10万元罚款。"])
    (externalFacts := ["成立日/停业起始日、核查日、正当理由、依法歇业备案及逾期未变更登记状态。"])

theorem art260_six_month_threshold_full_characterization (a c : Ymd) (strict : Bool) :
    (art260SixMonthThreshold a c strict = .established ↔
      a.valid = true ∧ c.valid = true ∧
      ∃ t, a.addMonthsClamped? 6 = some t ∧
        (if strict then t.lt c else t.le c) = true) ∧
    (art260SixMonthThreshold a c strict = .negated ↔
      a.valid = true ∧ c.valid = true ∧
      ∃ t, a.addMonthsClamped? 6 = some t ∧
        (if strict then t.lt c else t.le c) = false) ∧
    (art260SixMonthThreshold a c strict = .undetermined ↔
      a.valid = false ∨ c.valid = false ∨ a.addMonthsClamped? 6 = none) := by
  unfold art260SixMonthThreshold
  cases ha : a.valid <;> cases hc : c.valid
  · simp
  · simp
  · simp
  · simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, true_and]
    cases ht : a.addMonthsClamped? 6 with
    | none => simp
    | some t =>
      cases strict
      · cases hle : t.le c <;> simp [FactStatus.ofBool, hle]
      · cases hlt : t.lt c <;> simp [FactStatus.ofBool, hlt]

theorem art260_dormancy_and_change_full_iff (f : Art260DormancyAndChangeFacts) :
    ((art260Evaluate f).revocationPermitted = .established ↔
      ((f.neverCommencedWithoutJustifiedReason = .established ∧
        art260SixMonthThreshold f.establishmentDate f.checkDate true = .established) ∨
       (f.voluntarilyCeasedBusiness = .established ∧
        art260SixMonthThreshold f.cessationStartDate f.checkDate false = .established)) ∧
      f.filedLawfulSuspensionOfBusiness = .negated) ∧
    ((art260Evaluate f).revocationPermitted = .negated ↔
      ((f.neverCommencedWithoutJustifiedReason = .negated ∨
        art260SixMonthThreshold f.establishmentDate f.checkDate true = .negated) ∧
       (f.voluntarilyCeasedBusiness = .negated ∨
        art260SixMonthThreshold f.cessationStartDate f.checkDate false = .negated)) ∨
      f.filedLawfulSuspensionOfBusiness = .established) ∧
    ((art260Evaluate f).changeRegistrationFineInRange = .established ↔
      f.failedChangeRegistrationAndOverdue = .established ∧
      1_000_000 ≤ f.proposedChangeFineFen ∧ f.proposedChangeFineFen ≤ 10_000_000) ∧
    ((art260Evaluate f).changeRegistrationFineInRange = .negated ↔
      f.failedChangeRegistrationAndOverdue = .negated ∨
      ¬ (1_000_000 ≤ f.proposedChangeFineFen ∧ f.proposedChangeFineFen ≤ 10_000_000)) := by
  unfold art260Evaluate
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [FactStatus.and_eq_established_iff, fs_or_eq_established_iff, (fs_not_iff _).1]
  · simp only [fs_and_eq_negated_iff, FactStatus.or_eq_negated_iff, (fs_not_iff _).2]
  · simp only [FactStatus.and_eq_established_iff, (fs_ofBool_iff _).1, decide_eq_true_eq]
  · simp only [fs_and_eq_negated_iff, (fs_ofBool_iff _).2, decide_eq_false_iff_not]

/-! ## 第261条至第264条：擅设外国分支机构、危害国安吊销执照、民事赔偿优先与刑事转致 -/

/-- 第261条外国公司擅自设立分支机构事实输入（金额单位：分）。 -/
@[legal_model] structure Art261UnauthorizedForeignBranchFacts where
  isForeignCompany : FactStatus
  establishedPrcBranchWithoutApproval : FactStatus
  proposedFineFen : Nat
  deriving DecidableEq, Repr

/-- 第261条执法触发与罚款合规结果。 -/
@[legal_model] structure Art261Outcome where
  orderCorrectionOrClosureTriggered : FactStatus
  fineWithinStatutoryRange : FactStatus
  deriving DecidableEq, Repr

/-- 第261条三态评估（责令改正或关闭，可并处5万–20万元罚款）。 -/
@[legal_model] def art261Evaluate (f : Art261UnauthorizedForeignBranchFacts) : Art261Outcome :=
  let trig := f.isForeignCompany.and f.establishedPrcBranchWithoutApproval
  { orderCorrectionOrClosureTriggered := trig
    fineWithinStatutoryRange :=
      trig.and (FactStatus.ofBool (decide (5_000_000 ≤ f.proposedFineFen ∧ f.proposedFineFen ≤ 20_000_000))) }

@[legal_model] def art261Model : LegalModel (Art261UnauthorizedForeignBranchFacts → Art261Outcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 261, "1"⟩,
     "外国公司违反本法规定，擅自在中华人民共和国境内设立分支机构的，由公司登记机关责令改正或者关闭，可以并处五万元以上二十万元以下的罚款。"⟩
    "外国公司未经批准擅自在境内设立分支机构的，由公司登记机关责令改正或关闭，可并处5万至20万元罚款。"
    "衔接第244条前置审批要求。"
    art261Evaluate
    (externalFacts := ["外国公司身份、未经批准设立分支机构事实及拟罚款金额。"])

theorem art261_unauthorized_foreign_branch_full_iff (f : Art261UnauthorizedForeignBranchFacts) :
    ((art261Evaluate f).orderCorrectionOrClosureTriggered = .established ↔
      f.isForeignCompany = .established ∧ f.establishedPrcBranchWithoutApproval = .established) ∧
    ((art261Evaluate f).orderCorrectionOrClosureTriggered = .negated ↔
      f.isForeignCompany = .negated ∨ f.establishedPrcBranchWithoutApproval = .negated) ∧
    ((art261Evaluate f).fineWithinStatutoryRange = .established ↔
      (art261Evaluate f).orderCorrectionOrClosureTriggered = .established ∧
      5_000_000 ≤ f.proposedFineFen ∧ f.proposedFineFen ≤ 20_000_000) ∧
    ((art261Evaluate f).fineWithinStatutoryRange = .negated ↔
      (art261Evaluate f).orderCorrectionOrClosureTriggered = .negated ∨
      ¬ (5_000_000 ≤ f.proposedFineFen ∧ f.proposedFineFen ≤ 20_000_000)) := by
  unfold art261Evaluate
  refine ⟨FactStatus.and_eq_established_iff _ _, fs_and_eq_negated_iff _ _, ?_, ?_⟩
  · simp only [FactStatus.and_eq_established_iff, (fs_ofBool_iff _).1, decide_eq_true_eq, and_assoc]
  · simp only [fs_and_eq_negated_iff, (fs_ofBool_iff _).2, decide_eq_false_iff_not]

/-- 第262条危害国家安全、社会公共利益严重违法吊销营业执照事实输入。 -/
@[legal_model] structure Art262NationalSecurityRevocationFacts where
  usedCompanyName : FactStatus
  endangeredNationalSecurityOrPublicInterest : FactStatus
  isSeriousIllegalAct : FactStatus
  deriving DecidableEq, Repr

/-- 第262条强制吊销营业执照三态判定。 -/
@[legal_model] def art262LicenseRevoked (f : Art262NationalSecurityRevocationFacts) : FactStatus :=
  FactStatus.all
    [f.usedCompanyName, f.endangeredNationalSecurityOrPublicInterest, f.isSeriousIllegalAct]

@[legal_model] def art262Model : LegalModel (Art262NationalSecurityRevocationFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 262, "1"⟩,
     "利用公司名义从事危害国家安全、社会公共利益的严重违法行为的，吊销营业执照。"⟩
    "利用公司名义从事危害国家安全或社会公共利益的严重违法行为的，直接吊销营业执照。"
    "须同时具备利用公司名义、危害国家安全或社会公共利益及达到严重违法程度三项要件。"
    art262LicenseRevoked
    (externalFacts := ["是否利用公司名义、是否危害国家安全或社会公共利益及违法严重程度认定。"])

theorem art262_national_security_revocation_iff (f : Art262NationalSecurityRevocationFacts) :
    (art262LicenseRevoked f = .established ↔
      f.usedCompanyName = .established ∧
      f.endangeredNationalSecurityOrPublicInterest = .established ∧
      f.isSeriousIllegalAct = .established) ∧
    (art262LicenseRevoked f = .negated ↔
      f.usedCompanyName = .negated ∨
      f.endangeredNationalSecurityOrPublicInterest = .negated ∨
      f.isSeriousIllegalAct = .negated) := by
  unfold art262LicenseRevoked
  constructor
  · simp only [FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
  · simp only [fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left]

/-- 第263条民事赔偿责任优先于行政罚款与刑事罚金事实输入（金额单位：分）。 -/
@[legal_model] structure Art263CivilPriorityFacts where
  companyViolatedLaw : FactStatus
  availableAssetsFen : Nat
  civilCompensationOwedFen : Nat
  adminAndCriminalFinesOwedFen : Nat
  deriving DecidableEq, Repr

/-- 第263条民事优先分配结果（精确整数分）。 -/
@[legal_model] structure Art263Outcome where
  insufficientAssetsTriggered : FactStatus
  paidToCivilCompensationFen : Nat
  paidToFinesFen : Nat
  deriving DecidableEq, Repr

/-- 第263条精确分配函数：财产不足以同时支付民事赔偿和罚款、罚金时，全部可用财产优先全额清偿民事赔偿，剩余部分方用于缴纳罚款、罚金。 -/
@[legal_model] def art263Allocate (f : Art263CivilPriorityFacts) : Art263Outcome :=
  let civilPaid := min f.availableAssetsFen f.civilCompensationOwedFen
  let rem := f.availableAssetsFen - civilPaid
  let finePaid := min rem f.adminAndCriminalFinesOwedFen
  { insufficientAssetsTriggered :=
      f.companyViolatedLaw.and
        (FactStatus.ofBool (decide (f.availableAssetsFen < f.civilCompensationOwedFen + f.adminAndCriminalFinesOwedFen)))
    paidToCivilCompensationFen := civilPaid
    paidToFinesFen := finePaid }

@[legal_model] def art263Model : LegalModel (Art263CivilPriorityFacts → Art263Outcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 263, "1"⟩,
     "公司违反本法规定，应当承担民事赔偿责任和缴纳罚款、罚金的，其财产不足以支付时，先承担民事赔偿责任。"⟩
    "公司财产不足以同时承担民事赔偿责任与缴纳行政罚款、刑事罚金时，先承担民事赔偿责任（与《民法典》第187条民事责任优先原则呼应）。"
    "以精确整数分证明：只要民事赔偿尚未获足额清偿，罚款与罚金实得恒为0。"
    art263Allocate
    (externalFacts := ["公司违法状态、可用财产净额、民事赔偿总额及罚款罚金总额。"])

theorem art263_civil_priority_full (f : Art263CivilPriorityFacts) :
    ((art263Allocate f).insufficientAssetsTriggered = .established ↔
      f.companyViolatedLaw = .established ∧
      f.availableAssetsFen < f.civilCompensationOwedFen + f.adminAndCriminalFinesOwedFen) ∧
    ((art263Allocate f).insufficientAssetsTriggered = .negated ↔
      f.companyViolatedLaw = .negated ∨
      f.civilCompensationOwedFen + f.adminAndCriminalFinesOwedFen ≤ f.availableAssetsFen) ∧
    (art263Allocate f).paidToCivilCompensationFen = min f.availableAssetsFen f.civilCompensationOwedFen ∧
    (art263Allocate f).paidToFinesFen =
      min (f.availableAssetsFen - min f.availableAssetsFen f.civilCompensationOwedFen)
          f.adminAndCriminalFinesOwedFen ∧
    (f.availableAssetsFen ≤ f.civilCompensationOwedFen → (art263Allocate f).paidToFinesFen = 0) ∧
    (art263Allocate f).paidToCivilCompensationFen + (art263Allocate f).paidToFinesFen ≤
      f.availableAssetsFen := by
  unfold art263Allocate
  refine ⟨?_, ?_, rfl, rfl, ?_, ?_⟩
  · simp only [FactStatus.and_eq_established_iff, (fs_ofBool_iff _).1, decide_eq_true_eq]
  · simp only [fs_and_eq_negated_iff, (fs_ofBool_iff _).2, decide_eq_false_iff_not, Nat.not_lt]
  · intro hle
    have hmin : min f.availableAssetsFen f.civilCompensationOwedFen = f.availableAssetsFen :=
      Nat.min_eq_left hle
    simp [hmin]
  · dsimp only; omega

/-- 第264条构成犯罪依法追究刑事责任事实输入。 -/
@[legal_model] structure Art264CriminalReferralFacts where
  violatedCompanyLaw : FactStatus
  constitutesCrimeUnderCriminalLaw : FactStatus
  deriving DecidableEq, Repr

/-- 第264条依法追究刑事责任三态判定。 -/
@[legal_model] def art264CriminalLiabilityTriggered (f : Art264CriminalReferralFacts) : FactStatus :=
  f.violatedCompanyLaw.and f.constitutesCrimeUnderCriminalLaw

@[legal_model] def art264Model : LegalModel (Art264CriminalReferralFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 264, "1"⟩,
     "违反本法规定，构成犯罪的，依法追究刑事责任。"⟩
    "违反公司法规定并达到《刑法》入罪标准的，依法追究刑事责任。"
    "具体罪名（如虚报注册资本罪、虚假出资抽逃出资罪、背信损害上市公司利益罪等）适用《刑法》。"
    art264CriminalLiabilityTriggered
    (externalFacts := ["违反本法事实及是否构成刑法规定犯罪。"])

theorem art264_criminal_referral_iff (f : Art264CriminalReferralFacts) :
    (art264CriminalLiabilityTriggered f = .established ↔
      f.violatedCompanyLaw = .established ∧ f.constitutesCrimeUnderCriminalLaw = .established) ∧
    (art264CriminalLiabilityTriggered f = .negated ↔
      f.violatedCompanyLaw = .negated ∨ f.constitutesCrimeUnderCriminalLaw = .negated) := by
  unfold art264CriminalLiabilityTriggered
  exact ⟨FactStatus.and_eq_established_iff _ _, fs_and_eq_negated_iff _ _⟩

/-! ## 第265条：四项核心法定用语定义（含第2项控股股东恰好50%边界缺口双候选证明） -/

/-- 第265条第2项“控股股东”关于持股/出资恰好等于50%（`2 * holding = total`）时的两种法学读法：
- `literalStrictText`：严格按条文字面“超过百分之五十”（`total < 2 * holding`）或“虽然低于百分之五十（`2 * holding < total`），但……已足以产生重大影响”，恰好50%落入字面真空；
- `systematicAtMostFifty`：按立法目的体系解释，将后半句实质理解为“虽未超过百分之五十（`2 * holding ≤ total`），但依表决权足以产生重大影响”，涵盖恰好50%且具重大影响的情形。 -/
@[legal_auxiliary "用于并列对照第265条第2项“超过50%”与“低于50%”之间恰好50%边界缺口的两种法学读法"]
inductive Art265ControllingShareholderReading where
  | literalStrictText
  | systematicAtMostFifty
  deriving DecidableEq, Repr

/-- 第265条第2项控股股东认定事实输入。 -/
@[legal_model] structure Art265ControllingShareholderFacts where
  totalCapitalOrShares : Nat
  holderCapitalOrShares : Nat
  votingRightsSufficientForMajorInfluence : FactStatus
  deriving DecidableEq, Repr

/-- 第265条第2项控股股东资格三态判定（在两种读法下分别评估）。 -/
@[legal_model] def art265IsControllingShareholder
    (r : Art265ControllingShareholderReading) (f : Art265ControllingShareholderFacts) : FactStatus :=
  let positiveTotal := FactStatus.ofBool (decide (0 < f.totalCapitalOrShares ∧ f.holderCapitalOrShares ≤ f.totalCapitalOrShares))
  let strictlyOverFifty := FactStatus.ofBool (decide (f.totalCapitalOrShares < 2 * f.holderCapitalOrShares))
  let influenceBranch :=
    match r with
    | .literalStrictText =>
        (FactStatus.ofBool (decide (2 * f.holderCapitalOrShares < f.totalCapitalOrShares))).and
          f.votingRightsSufficientForMajorInfluence
    | .systematicAtMostFifty =>
        (FactStatus.ofBool (decide (2 * f.holderCapitalOrShares ≤ f.totalCapitalOrShares))).and
          f.votingRightsSufficientForMajorInfluence
  positiveTotal.and (strictlyOverFifty.or influenceBranch)

/-- 第265条其余三项定义（高级管理人员、实际控制人、关联关系含国家控股企业除外）事实输入。 -/
@[legal_model] structure Art265OtherDefinitionsFacts where
  isManagerDeputyCfoListedSecretaryOrCharterOfficer : FactStatus
  canActuallyDominateViaInvestmentAgreementOrOther : FactStatus
  isRelatedEnterpriseOrProfitTransferRelation : FactStatus
  onlyCommonStateControl : FactStatus
  deriving DecidableEq, Repr

/-- 第265条第1、3、4项法定定义综合结果。 -/
@[legal_model] structure Art265OtherOutcome where
  isSeniorOfficer : FactStatus
  isActualController : FactStatus
  isRelatedRelationship : FactStatus
  deriving DecidableEq, Repr

/-- 第265条第1、3、4项评估（第4项但书：国家控股的企业之间不仅因为同受国家控股而具有关联关系）。 -/
@[legal_model] def art265EvaluateOthers (f : Art265OtherDefinitionsFacts) : Art265OtherOutcome :=
  { isSeniorOfficer := f.isManagerDeputyCfoListedSecretaryOrCharterOfficer
    isActualController := f.canActuallyDominateViaInvestmentAgreementOrOther
    isRelatedRelationship :=
      f.isRelatedEnterpriseOrProfitTransferRelation.and f.onlyCommonStateControl.not }

@[legal_model] def art265ControllingModel :
    LegalModel (Art265ControllingShareholderReading → Art265ControllingShareholderFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 265, "1.2"⟩,
     "（二）控股股东，是指其出资额占有限责任公司资本总额超过百分之五十或者其持有的股份占股份有限公司股本总额超过百分之五十的股东；出资额或者持有股份的比例虽然低于百分之五十，但依其出资额或者持有的股份所享有的表决权已足以对股东会的决议产生重大影响的股东。"⟩
    "第265条第2项字面规定“超过50%”与“低于50%且足以产生重大影响”两档，恰好等于50%（2 * holding = total）落入字面措辞真空；并列登记严格字面读法与体系包含读法为未核验候选解释。"
    "两读法仅在 `0 < total ∧ 2 * holding = total ∧ votingRightsSufficientForMajorInfluence = .established` 时分歧。"
    art265IsControllingShareholder
    (methods := [.literal, .systematic])
    (supporting :=
      [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 265, "1"⟩,
        "本法下列用语的含义："⟩ "第265条第1款统领句。"])
    (externalFacts := ["公司资本/股本总额、股东出资额/持股数及表决权重大影响认定。"])

@[legal_model] def art265OtherDefsModel :
    LegalModel (Art265OtherDefinitionsFacts → Art265OtherOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 265, "1.1"⟩,
     "（一）高级管理人员，是指公司的经理、副经理、财务负责人，上市公司董事会秘书和公司章程规定的其他人员。"⟩
    "第265条第1、3、4项分别界定高级管理人员、实际控制人与关联关系，并明文排除国家控股企业之间仅因同受国家控股而构成关联关系。"
    "2023年修订第2项取消旧法“控股股东”需“占资本总额50%以上”表述，改为“超过百分之五十”，从而在字面上制造了恰好50%与后半句“低于百分之五十”之间的措辞缺口。"
    art265EvaluateOthers
    (supporting :=
      [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 265, "1.3"⟩,
        "（三）实际控制人，是指通过投资关系、协议或者其他安排，能够实际支配公司行为的人。"⟩ "第265条第1款第3项。",
       .related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 265, "1.4"⟩,
        "（四）关联关系，是指公司控股股东、实际控制人、董事、监事、高级管理人员与其直接或者间接控制的企业之间的关系，以及可能导致公司利益转移的其他关系。但是，国家控股的企业之间不仅因为同受国家控股而具有关联关系。"⟩
        "第265条第1款第4项。"])
    (externalFacts := ["高管职务、实际支配关系、关联关系与是否仅同受国家控股。"])

/-- 第265条第2项双候选解释登记（均标为 `.unverified`）。 -/
@[legal_model] def art265ControllingCandidate (r : Art265ControllingShareholderReading) :
    Interpretation.Candidate Art265ControllingShareholderFacts where
  id := match r with
    | .literalStrictText => "company_law.art265_2.literalStrictText"
    | .systematicAtMostFifty => "company_law.art265_2.systematicAtMostFifty"
  provisionId := "cn_03_007#265.1.2"
  methods := match r with
    | .literalStrictText => [.literal]
    | .systematicAtMostFifty => [.systematic, .purposive]
  basis := {
    kind := .doctrinalOpinion
    sourceTitle := "《公司法》第265条第2项“超过50%”与“低于50%”间恰好50%边界缺口对照（待法学复核）"
    scopeNote := "检验股东恰好持有50%股权且足以对股东会决议产生重大影响时的控股股东认定分歧"
  }
  status := .unverified
  applies := fun f => 0 < f.totalCapitalOrShares ∧ f.holderCapitalOrShares ≤ f.totalCapitalOrShares
  holds := fun f => art265IsControllingShareholder r f = .established

@[legal_model] def art265CandidateModel :
    LegalModel (Art265ControllingShareholderReading → Interpretation.Candidate Art265ControllingShareholderFacts) :=
  art265ControllingModel.withExpected art265ControllingCandidate
    "将第265条第2项严格字面读法与体系包含50%读法登记为未核验候选解释。"
    "不预设任一口径为有权解释。"

/-- **发现 C（第265条第2项全分支与精确分歧域全称定理）**：
完整刻画两读法的成立与否定充要条件，并证明严格字面读法与体系包含读法结论一致，当且仅当不存在
“有效持股且恰好等于50%（`2 * holding = total`）且对股东会决议具重大影响”的情形。 -/
theorem art265_controlling_shareholder_full_and_exact_disagreement
    (f : Art265ControllingShareholderFacts) :
    (art265IsControllingShareholder .literalStrictText f = .established ↔
      0 < f.totalCapitalOrShares ∧ f.holderCapitalOrShares ≤ f.totalCapitalOrShares ∧
      (f.totalCapitalOrShares < 2 * f.holderCapitalOrShares ∨
       (2 * f.holderCapitalOrShares < f.totalCapitalOrShares ∧
        f.votingRightsSufficientForMajorInfluence = .established))) ∧
    (art265IsControllingShareholder .literalStrictText f = .negated ↔
      ¬ (0 < f.totalCapitalOrShares ∧ f.holderCapitalOrShares ≤ f.totalCapitalOrShares) ∨
      (¬ (f.totalCapitalOrShares < 2 * f.holderCapitalOrShares) ∧
       (¬ (2 * f.holderCapitalOrShares < f.totalCapitalOrShares) ∨
        f.votingRightsSufficientForMajorInfluence = .negated))) ∧
    (art265IsControllingShareholder .systematicAtMostFifty f = .established ↔
      0 < f.totalCapitalOrShares ∧ f.holderCapitalOrShares ≤ f.totalCapitalOrShares ∧
      (f.totalCapitalOrShares < 2 * f.holderCapitalOrShares ∨
       (2 * f.holderCapitalOrShares ≤ f.totalCapitalOrShares ∧
        f.votingRightsSufficientForMajorInfluence = .established))) ∧
    (art265IsControllingShareholder .systematicAtMostFifty f = .negated ↔
      ¬ (0 < f.totalCapitalOrShares ∧ f.holderCapitalOrShares ≤ f.totalCapitalOrShares) ∨
      (¬ (f.totalCapitalOrShares < 2 * f.holderCapitalOrShares) ∧
       (¬ (2 * f.holderCapitalOrShares ≤ f.totalCapitalOrShares) ∨
        f.votingRightsSufficientForMajorInfluence = .negated))) ∧
    ((art265IsControllingShareholder .literalStrictText f = .established ↔
      art265IsControllingShareholder .systematicAtMostFifty f = .established) ↔
      ¬ (0 < f.totalCapitalOrShares ∧
         2 * f.holderCapitalOrShares = f.totalCapitalOrShares ∧
         f.votingRightsSufficientForMajorInfluence = .established)) := by
  have hLit :
      art265IsControllingShareholder .literalStrictText f = .established ↔
        0 < f.totalCapitalOrShares ∧ f.holderCapitalOrShares ≤ f.totalCapitalOrShares ∧
        (f.totalCapitalOrShares < 2 * f.holderCapitalOrShares ∨
         (2 * f.holderCapitalOrShares < f.totalCapitalOrShares ∧
          f.votingRightsSufficientForMajorInfluence = .established)) := by
    unfold art265IsControllingShareholder
    simp only [FactStatus.and_eq_established_iff, fs_or_eq_established_iff,
      (fs_ofBool_iff _).1, decide_eq_true_eq, and_assoc]
  have hLitNeg :
      art265IsControllingShareholder .literalStrictText f = .negated ↔
        ¬ (0 < f.totalCapitalOrShares ∧ f.holderCapitalOrShares ≤ f.totalCapitalOrShares) ∨
        (¬ (f.totalCapitalOrShares < 2 * f.holderCapitalOrShares) ∧
         (¬ (2 * f.holderCapitalOrShares < f.totalCapitalOrShares) ∨
          f.votingRightsSufficientForMajorInfluence = .negated)) := by
    unfold art265IsControllingShareholder
    simp only [fs_and_eq_negated_iff, FactStatus.or_eq_negated_iff,
      (fs_ofBool_iff _).2, decide_eq_false_iff_not]
  have hSys :
      art265IsControllingShareholder .systematicAtMostFifty f = .established ↔
        0 < f.totalCapitalOrShares ∧ f.holderCapitalOrShares ≤ f.totalCapitalOrShares ∧
        (f.totalCapitalOrShares < 2 * f.holderCapitalOrShares ∨
         (2 * f.holderCapitalOrShares ≤ f.totalCapitalOrShares ∧
          f.votingRightsSufficientForMajorInfluence = .established)) := by
    unfold art265IsControllingShareholder
    simp only [FactStatus.and_eq_established_iff, fs_or_eq_established_iff,
      (fs_ofBool_iff _).1, decide_eq_true_eq, and_assoc]
  have hSysNeg :
      art265IsControllingShareholder .systematicAtMostFifty f = .negated ↔
        ¬ (0 < f.totalCapitalOrShares ∧ f.holderCapitalOrShares ≤ f.totalCapitalOrShares) ∨
        (¬ (f.totalCapitalOrShares < 2 * f.holderCapitalOrShares) ∧
         (¬ (2 * f.holderCapitalOrShares ≤ f.totalCapitalOrShares) ∨
          f.votingRightsSufficientForMajorInfluence = .negated)) := by
    unfold art265IsControllingShareholder
    simp only [fs_and_eq_negated_iff, FactStatus.or_eq_negated_iff,
      (fs_ofBool_iff _).2, decide_eq_false_iff_not]
  refine ⟨hLit, hLitNeg, hSys, hSysNeg, ?_⟩
  rw [hLit, hSys]
  constructor
  · intro hiff ⟨hpos, heq, hinf⟩
    have hle : f.holderCapitalOrShares ≤ f.totalCapitalOrShares := by omega
    have hR : 0 < f.totalCapitalOrShares ∧ f.holderCapitalOrShares ≤ f.totalCapitalOrShares ∧
        (f.totalCapitalOrShares < 2 * f.holderCapitalOrShares ∨
         (2 * f.holderCapitalOrShares ≤ f.totalCapitalOrShares ∧
          f.votingRightsSufficientForMajorInfluence = .established)) :=
      ⟨hpos, hle, Or.inr ⟨by omega, hinf⟩⟩
    have hL := hiff.mpr hR
    rcases hL.2.2 with hgt | ⟨hlt, _⟩ <;> omega
  · intro hnot
    constructor
    · rintro ⟨hpos, hle, hgt | ⟨hlt, hinf⟩⟩
      · exact ⟨hpos, hle, Or.inl hgt⟩
      · exact ⟨hpos, hle, Or.inr ⟨by omega, hinf⟩⟩
    · rintro ⟨hpos, hle, hgt | ⟨hle2, hinf⟩⟩
      · exact ⟨hpos, hle, Or.inl hgt⟩
      · by_cases heq : 2 * f.holderCapitalOrShares = f.totalCapitalOrShares
        · exact False.elim (hnot ⟨hpos, heq, hinf⟩)
        · exact ⟨hpos, hle, Or.inr ⟨by omega, hinf⟩⟩

/-- 第265条第2项非空真分歧见证：恰持股50%（500/1000）且对股东会决议足以产生重大影响时，严格字面读法与体系包含读法结论相反。 -/
theorem art265_exact_fifty_percent_disagree :
    Interpretation.DisagreeOn
      (fun f : Art265ControllingShareholderFacts =>
        0 < f.totalCapitalOrShares ∧ f.holderCapitalOrShares ≤ f.totalCapitalOrShares)
      (art265ControllingCandidate .literalStrictText).holds
      (art265ControllingCandidate .systematicAtMostFifty).holds := by
  refine ⟨⟨1000, 500, .established⟩, by decide, Or.inr ⟨?_, ?_⟩⟩
  · simp only [art265ControllingCandidate]; decide
  · simp only [art265ControllingCandidate]; decide

theorem art265_other_definitions_full_iff (f : Art265OtherDefinitionsFacts) :
    (art265EvaluateOthers f).isSeniorOfficer = f.isManagerDeputyCfoListedSecretaryOrCharterOfficer ∧
    (art265EvaluateOthers f).isActualController = f.canActuallyDominateViaInvestmentAgreementOrOther ∧
    ((art265EvaluateOthers f).isRelatedRelationship = .established ↔
      f.isRelatedEnterpriseOrProfitTransferRelation = .established ∧
      f.onlyCommonStateControl = .negated) ∧
    ((art265EvaluateOthers f).isRelatedRelationship = .negated ↔
      f.isRelatedEnterpriseOrProfitTransferRelation = .negated ∨
      f.onlyCommonStateControl = .established) := by
  unfold art265EvaluateOthers
  refine ⟨rfl, rfl, ?_, ?_⟩
  · rw [FactStatus.and_eq_established_iff, (fs_not_iff _).1]
  · rw [fs_and_eq_negated_iff, (fs_not_iff _).2]

/-! ## 第266条：2024-07-01 施行时间精确公历边界与存量公司出资期限过渡调整 -/

/-- 第266条第1款规定的2023年修订《公司法》施行日期（2024年7月1日）。 -/
@[legal_model] def companyLaw2023EffectiveYmd : Ymd :=
  ⟨2024, 7, 1⟩

/-- 第266条第1款生效时间精确公历判定（非法公历日期失败关闭返回 `.undetermined`）。 -/
@[legal_model] def art266InForceOn (queryDate : Ymd) : FactStatus :=
  if !queryDate.valid then .undetermined
  else FactStatus.ofBool (companyLaw2023EffectiveYmd.le queryDate)

/-- 第266条第2款存量公司出资期限过渡调整事实输入。 -/
@[legal_model] structure Art266TransitionalFacts where
  queryDate : Ymd
  registeredBeforeEffectiveDate : FactStatus
  contributionTermExceedsStatutoryLimit : FactStatus
  exemptByLawAdminRegOrStateCouncil : FactStatus
  termOrAmountObviouslyAbnormal : FactStatus
  deriving DecidableEq, Repr

/-- 第266条生效状态、逐步调整义务与登记机关要求及时调整权能综合结果。 -/
@[legal_model] structure Art266Outcome where
  statuteInForce : FactStatus
  mustGraduallyAdjustContributionTerm : FactStatus
  registryMayRequireTimelyAdjustment : FactStatus
  deriving DecidableEq, Repr

/-- 第266条全分支三态评估。 -/
@[legal_model] def art266Evaluate (f : Art266TransitionalFacts) : Art266Outcome :=
  let inForce := art266InForceOn f.queryDate
  let gradual :=
    FactStatus.all
      [inForce,
       f.registeredBeforeEffectiveDate,
       f.contributionTermExceedsStatutoryLimit,
       f.exemptByLawAdminRegOrStateCouncil.not]
  let intervene :=
    FactStatus.all
      [inForce,
       f.registeredBeforeEffectiveDate,
       f.termOrAmountObviouslyAbnormal]
  { statuteInForce := inForce
    mustGraduallyAdjustContributionTerm := gradual
    registryMayRequireTimelyAdjustment := intervene }

@[legal_model] def art266Model : LegalModel (Art266TransitionalFacts → Art266Outcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 266, "1"⟩,
     "本法自2024年7月1日起施行。"⟩
    "2023年修订《公司法》自2024年7月1日起施行；施行前已登记设立且出资期限超期的存量公司，除法律、行政法规或国务院另有规定外应当逐步调整至法定期限以内，出资期限或出资额明显异常的公司登记机关可依法要求及时调整。"
    "配套《国务院关于实施〈中华人民共和国公司法〉注册资本登记管理制度的规定》（2024年7月1日施行）细化了3年过渡期与30年/10亿元明显异常认定标准。"
    art266Evaluate
    (supporting :=
      [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 266, "2"⟩,
        "本法施行前已登记设立的公司，出资期限超过本法规定的期限的，除法律、行政法规或者国务院另有规定外，应当逐步调整至本法规定的期限以内；对于出资期限、出资额明显异常的，公司登记机关可以依法要求其及时调整。具体实施办法由国务院规定。"⟩
        "第266条第2款规定存量公司出资期限过渡调整及登记机关异常干预权。"])
    (externalFacts := ["核查公历日期、公司设立日期、出资期限及金额是否超期或明显异常、是否存在法定豁免。"])

theorem art266_in_force_full_characterization (d : Ymd) :
    (art266InForceOn d = .established ↔
      d.valid = true ∧ companyLaw2023EffectiveYmd.le d = true) ∧
    (art266InForceOn d = .negated ↔
      d.valid = true ∧ companyLaw2023EffectiveYmd.le d = false) ∧
    (art266InForceOn d = .undetermined ↔ d.valid = false) := by
  unfold art266InForceOn
  cases d.valid <;> cases companyLaw2023EffectiveYmd.le d <;> decide

theorem art266_transitional_full_iff (f : Art266TransitionalFacts) :
    (art266Evaluate f).statuteInForce = art266InForceOn f.queryDate ∧
    ((art266Evaluate f).mustGraduallyAdjustContributionTerm = .established ↔
      art266InForceOn f.queryDate = .established ∧
      f.registeredBeforeEffectiveDate = .established ∧
      f.contributionTermExceedsStatutoryLimit = .established ∧
      f.exemptByLawAdminRegOrStateCouncil = .negated) ∧
    ((art266Evaluate f).mustGraduallyAdjustContributionTerm = .negated ↔
      art266InForceOn f.queryDate = .negated ∨
      f.registeredBeforeEffectiveDate = .negated ∨
      f.contributionTermExceedsStatutoryLimit = .negated ∨
      f.exemptByLawAdminRegOrStateCouncil = .established) ∧
    ((art266Evaluate f).registryMayRequireTimelyAdjustment = .established ↔
      art266InForceOn f.queryDate = .established ∧
      f.registeredBeforeEffectiveDate = .established ∧
      f.termOrAmountObviouslyAbnormal = .established) ∧
    ((art266Evaluate f).registryMayRequireTimelyAdjustment = .negated ↔
      art266InForceOn f.queryDate = .negated ∨
      f.registeredBeforeEffectiveDate = .negated ∨
      f.termOrAmountObviouslyAbnormal = .negated) := by
  unfold art266Evaluate
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · simp only [FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, (fs_not_iff _).1]
  · simp only [fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, (fs_not_iff _).2]
  · simp only [FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
  · simp only [fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left]

/-- 第266条生效临界日期见证：2024-06-30 未生效，2024-07-01 正式施行，2023-02-29 非法日期失败关闭返回未决。 -/
theorem art266_effective_date_boundary :
    art266InForceOn ⟨2024, 6, 30⟩ = .negated ∧
    art266InForceOn ⟨2024, 7, 1⟩ = .established ∧
    art266InForceOn ⟨2023, 2, 29⟩ = .undetermined := by
  decide

end CnLaw.Semantics.CivilCommercial.CompanyLawPart2.LegalLiabilityAndSupplementary
