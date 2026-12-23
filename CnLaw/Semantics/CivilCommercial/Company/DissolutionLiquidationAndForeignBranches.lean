import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国公司法》第229至249条：公司解散清算与外国公司分支机构

本模块对《中华人民共和国公司法》（2023年12月29日第二次修订，2024年7月1日起施行，`cn_03_007`）
第十二章（公司解散和清算，第229至242条）与第十三章（外国公司的分支机构，第243至249条）
共 21 条条款建立纯内核三态语义模型、精确公历期限计算与显性归责标准不对称证明。

## 阅读导航与核心发现
1. **公司解散与存续（第229至231条）**：五类法定解散事由（`EnumerationMapping`）与10日内国家企业信用信息公示系统公示、
   第1/2项解散事由且尚未分配财产时修改章程或股东会决议存续（有限公司全体2/3 vs 股份公司出席2/3）、持股10%以上表决权股东
   司法解散僵局之诉。
2. **清算程序、简易注销与强制注销（第232至242条）**：第1/2/4/5项强制清算（合并分立除外）及董事为法定清算义务人15日内组组、
   人民法院指定清算组（利害关系人及行政机关/登记机关双轨申请）、清算组七项法定职权（`EnumerationMapping`）、
   10日通知/60日公告/30日或45日债权申报与申报期清偿禁令、四级法定清偿顺位与清算期禁止无关经营及提前分配、资不抵债破产申请移交、
   清算组成员忠实勤勉义务与归责标准不对称（对公司“怠于履行职责”即赔 vs 对债权人须“故意或重大过失”方赔）、清算报告确认注销、
   简易注销（全体股东承诺+20日公告+20日内申请+承诺不实连带责任）、强制注销（吊销关闭撤销满3年精确公历+60日公告+原责任不受影响）
   与破产清算转致《企业破产法》。
3. **外国公司分支机构（第243至249条）**：外国公司定义、审批与登记领照、境内代表人及相适应运营资金、名称标明国籍责任形式
   与置备章程、不具中国法人资格及外国公司民事责任、守法与公序良俗及合法权益保护、撤销清偿清算及清偿前禁止财产转移出境。
-/

namespace CnLaw.Semantics.CivilCommercial.CompanyLawPart2.DissolutionLiquidationAndForeignBranches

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

/-! ## 第229条：五类法定解散事由与10日内公示义务 -/

/-- 第229条明列的五类法定解散事由。 -/
@[legal_model, legal_non_action] inductive Art229DissolutionCause where
  | charterTermExpiredOrOtherGround
  | shareholderResolution
  | mergerOrDivision
  | revokedClosedOrCancelled
  | courtDissolutionArt231
  deriving DecidableEq, Repr

@[legal_model] def art229Causes : LegalModel (List Art229DissolutionCause) :=
  LegalModel.ofAtoms
    (Reading.literal
      ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 229, "1"⟩,
       "公司因下列原因解散："⟩
      "第229条第1款明列章程届满或其他事由、股东会决议、合并分立、行政吊销关闭撤销、司法解散五类公司解散事由。"
      "第2款新增解散事由出现10日内通过国家企业信用信息公示系统公示义务。"
      (supporting :=
        [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 229, "1.1"⟩,
          "（一）公司章程规定的营业期限届满或者公司章程规定的其他解散事由出现；"⟩ "第229条第1款第1项。",
         .related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 229, "1.2"⟩,
          "（二）股东会决议解散；"⟩ "第229条第1款第2项。",
         .related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 229, "1.3"⟩,
          "（三）因公司合并或者分立需要解散；"⟩ "第229条第1款第3项。",
         .related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 229, "1.4"⟩,
          "（四）依法被吊销营业执照、责令关闭或者被撤销；"⟩ "第229条第1款第4项。",
         .related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 229, "1.5"⟩,
          "（五）人民法院依照本法第二百三十一条的规定予以解散。"⟩ "第229条第1款第5项。",
         .related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 229, "2"⟩,
          "公司出现前款规定的解散事由，应当在十日内将解散事由通过国家企业信用信息公示系统予以公示。"⟩ "第229条第2款。"]))
    [("公司章程规定的营业期限届满或者公司章程规定的其他解散事由出现", .charterTermExpiredOrOtherGround),
     ("股东会决议解散", .shareholderResolution),
     ("因公司合并或者分立需要解散", .mergerOrDivision),
     ("依法被吊销营业执照、责令关闭或者被撤销", .revokedClosedOrCancelled),
     ("人民法院依照本法第二百三十一条的规定予以解散", .courtDissolutionArt231)]

@[legal_model] def art229CausesMapping : LegalModel.EnumerationMapping art229Causes :=
  art229Causes.mapAtoms
    [("公司章程规定的营业期限届满或者公司章程规定的其他解散事由出现", .charterTermExpiredOrOtherGround),
     ("股东会决议解散", .shareholderResolution),
     ("因公司合并或者分立需要解散", .mergerOrDivision),
     ("依法被吊销营业执照、责令关闭或者被撤销", .revokedClosedOrCancelled),
     ("人民法院依照本法第二百三十一条的规定予以解散", .courtDissolutionArt231)]

/-- 第229条解散与10日公示事实输入。 -/
@[legal_model] structure Art229DissolutionFacts where
  cause : Art229DissolutionCause
  causeOccurred : FactStatus
  publishedOnNecips : FactStatus
  daysToPublish : Nat
  deriving DecidableEq, Repr

/-- 第229条解散事由公示合规三态判定。 -/
@[legal_model] def art229DisclosureCompliant (f : Art229DissolutionFacts) : FactStatus :=
  let covered : FactStatus :=
    match f.cause with
    | .charterTermExpiredOrOtherGround | .shareholderResolution | .mergerOrDivision
    | .revokedClosedOrCancelled | .courtDissolutionArt231 => .established
  fsImplies (covered.and f.causeOccurred)
    (f.publishedOnNecips.and (FactStatus.ofBool (decide (f.daysToPublish ≤ 10))))

@[legal_model] def art229Model : LegalModel (Art229DissolutionFacts → FactStatus) :=
  art229Causes.withExpected art229DisclosureCompliant
    "公司出现第229条第1款任一法定解散事由的，须在10日内通过国家企业信用信息公示系统予以公示。"
    "公示期限按精确自然日 `≤ 10` 核验。"

theorem art229_dissolution_disclosure_iff (f : Art229DissolutionFacts) :
    (art229DisclosureCompliant f = .established ↔
      f.causeOccurred = .negated ∨
      (f.publishedOnNecips = .established ∧ f.daysToPublish ≤ 10)) ∧
    (art229DisclosureCompliant f = .negated ↔
      f.causeOccurred = .established ∧
      (f.publishedOnNecips = .negated ∨ 10 < f.daysToPublish)) := by
  unfold art229DisclosureCompliant
  have hc :
      (match f.cause with
       | .charterTermExpiredOrOtherGround | .shareholderResolution | .mergerOrDivision
       | .revokedClosedOrCancelled | .courtDissolutionArt231 => FactStatus.established) = .established := by
    cases f.cause <;> rfl
  simp only [hc, FactStatus.established_and]
  constructor
  · rw [(fsImplies_iff _ _).1, FactStatus.and_eq_established_iff, (fs_ofBool_iff _).1,
      decide_eq_true_eq]
  · rw [(fsImplies_iff _ _).2, fs_and_eq_negated_iff, (fs_ofBool_iff _).2,
      decide_eq_false_iff_not, Nat.not_le]

/-! ## 第230条：解散后存续（仅第1/2项事由且尚未向股东分配财产） -/

/-- 第230条公司继续存续事实输入（按第2款分别区分有限公司全体股东表决权与股份公司出席会议股东所持表决权两类法定基数）。 -/
@[legal_model] structure Art230ContinuationFacts where
  cause : Art229DissolutionCause
  propertyNotYetDistributedToShareholders : FactStatus
  isLlc : Bool
  llcTotalVotingRights : Nat
  jscPresentVotingRights : Nat
  affirmativeVotes : Nat
  deriving DecidableEq, Repr

/-- 第230条公司可以通过修改章程或股东会决议继续存续三态判定：
仅第1项、第2项事由且尚未向股东分配财产；有限公司以全体股东表决权为分母、股份公司以出席会议股东所持表决权为分母，均须2/3以上通过。 -/
@[legal_model] def art230CanContinue (f : Art230ContinuationFacts) : FactStatus :=
  let eligibleCause : FactStatus :=
    match f.cause with
    | .charterTermExpiredOrOtherGround | .shareholderResolution => .established
    | .mergerOrDivision | .revokedClosedOrCancelled | .courtDissolutionArt231 => .negated
  let denom := if f.isLlc then f.llcTotalVotingRights else f.jscPresentVotingRights
  let twoThirdsMet :=
    FactStatus.ofBool
      (decide (0 < denom ∧ f.affirmativeVotes ≤ denom ∧ 2 * denom ≤ 3 * f.affirmativeVotes))
  FactStatus.all [eligibleCause, f.propertyNotYetDistributedToShareholders, twoThirdsMet]

@[legal_model] def art230Model : LegalModel (Art230ContinuationFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 230, "1"⟩,
     "公司有前条第一款第一项、第二项情形，且尚未向股东分配财产的，可以通过修改公司章程或者经股东会决议而存续。"⟩
    "2023年修订将决议存续适用范围从仅第1项扩展至第1项（章程届满等）和第2项（股东会决议解散），但以尚未向股东分配财产为前提，且须经法定三分之二特别多数通过。"
    "第3至5项解散事由不可通过本条决议存续；`isLlc = true` 时分母取 `llcTotalVotingRights`（全体股东表决权），`isLlc = false`（股份公司）时分母取 `jscPresentVotingRights`（出席股东所持表决权）。"
    art230CanContinue
    (supporting :=
      [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 230, "2"⟩,
        "依照前款规定修改公司章程或者经股东会决议，有限责任公司须经持有三分之二以上表决权的股东通过，股份有限公司须经出席股东会会议的股东所持表决权的三分之二以上通过。"⟩
        "第230条第2款规定有限公司与股份公司表决基数差异。"])
    (externalFacts := ["解散事由、是否已向股东分配财产、公司类型及表决权统计。"])

theorem art230_continuation_iff (f : Art230ContinuationFacts) :
    let denom := if f.isLlc then f.llcTotalVotingRights else f.jscPresentVotingRights
    (art230CanContinue f = .established ↔
      (f.cause = .charterTermExpiredOrOtherGround ∨ f.cause = .shareholderResolution) ∧
      f.propertyNotYetDistributedToShareholders = .established ∧
      0 < denom ∧ f.affirmativeVotes ≤ denom ∧ 2 * denom ≤ 3 * f.affirmativeVotes) ∧
    (art230CanContinue f = .negated ↔
      (f.cause ≠ .charterTermExpiredOrOtherGround ∧ f.cause ≠ .shareholderResolution) ∨
      f.propertyNotYetDistributedToShareholders = .negated ∨
      ¬ (0 < denom ∧ f.affirmativeVotes ≤ denom ∧ 2 * denom ≤ 3 * f.affirmativeVotes)) := by
  intro denom
  unfold art230CanContinue
  cases f.cause <;> constructor
  all_goals
    simp only [FactStatus.all_eq_established_iff, fs_all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      exists_eq_or_imp, exists_eq_left, reduceCtorEq, ne_eq, not_false_eq_true,
      not_true_eq_false, true_and, false_and, true_or, false_or, and_true, and_false,
      or_true, (fs_ofBool_iff _).1, (fs_ofBool_iff _).2, decide_eq_true_eq,
      decide_eq_false_iff_not]
  all_goals exact Iff.rfl

/-! ## 第231条：司法解散公司（经营管理严重困难与10%表决权门槛） -/

/-- 第231条司法解散公司请求权事实输入。 -/
@[legal_model] structure Art231JudicialDissolutionFacts where
  seriousManagementDifficulty : FactStatus
  continuedExistenceCausesMajorShareholderLoss : FactStatus
  cannotBeResolvedByOtherMeans : FactStatus
  totalVotingRights : Nat
  petitionerVotingRights : Nat
  deriving DecidableEq, Repr

/-- 第231条股东请求法院解散公司要件三态判定（`0 < total ∧ total ≤ 10 * petitioner`）。 -/
@[legal_model] def art231CanPetitionDissolution (f : Art231JudicialDissolutionFacts) : FactStatus :=
  FactStatus.all
    [f.seriousManagementDifficulty,
     f.continuedExistenceCausesMajorShareholderLoss,
     f.cannotBeResolvedByOtherMeans,
     FactStatus.ofBool (decide (0 < f.totalVotingRights ∧ f.totalVotingRights ≤ 10 * f.petitionerVotingRights))]

@[legal_model] def art231Model : LegalModel (Art231JudicialDissolutionFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 231, "1"⟩,
     "公司经营管理发生严重困难，继续存续会使股东利益受到重大损失，通过其他途径不能解决的，持有公司百分之十以上表决权的股东，可以请求人民法院解散公司。"⟩
    "同时满足经营管理严重困难、继续存续致股东利益重大损失、其他途径不能解决且原告持有公司10%以上表决权四项要件时，股东可诉请法院解散公司。"
    "具体“经营管理严重困难”判断标准结合《公司法解释（二）》第1条外部核定。"
    art231CanPetitionDissolution
    (externalFacts := ["公司僵局事实、重大损失风险、其他救济穷尽性及起诉股东所持表决权比例。"])

theorem art231_judicial_dissolution_iff (f : Art231JudicialDissolutionFacts) :
    (art231CanPetitionDissolution f = .established ↔
      f.seriousManagementDifficulty = .established ∧
      f.continuedExistenceCausesMajorShareholderLoss = .established ∧
      f.cannotBeResolvedByOtherMeans = .established ∧
      0 < f.totalVotingRights ∧
      f.totalVotingRights ≤ 10 * f.petitionerVotingRights) ∧
    (art231CanPetitionDissolution f = .negated ↔
      f.seriousManagementDifficulty = .negated ∨
      f.continuedExistenceCausesMajorShareholderLoss = .negated ∨
      f.cannotBeResolvedByOtherMeans = .negated ∨
      ¬ (0 < f.totalVotingRights ∧ f.totalVotingRights ≤ 10 * f.petitionerVotingRights)) := by
  unfold art231CanPetitionDissolution
  constructor
  · simp only [FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, (fs_ofBool_iff _).1, decide_eq_true_eq]
  · simp only [fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, (fs_ofBool_iff _).2, decide_eq_false_iff_not]

/-! ## 第232条：法定清算义务人（董事）、15日组成清算组与怠于清算赔偿责任 -/

/-- 第232条清算义务与清算组组成事实输入。 -/
@[legal_model] structure Art232LiquidationObligationFacts where
  cause : Art229DissolutionCause
  committeeFormedWithin15Days : FactStatus
  composedOfDirectors : FactStatus
  charterOrShareholdersSelectedOthers : FactStatus
  obligorFailedTimelyLiquidationDuty : FactStatus
  causedLossToCompanyOrCreditors : FactStatus
  deriving DecidableEq, Repr

/-- 第232条强制清算、组成合规与清算义务人赔偿责任结果。 -/
@[legal_model] structure Art232Outcome where
  liquidationMandatory : Bool
  formationCompliant : FactStatus
  obligorLiableForLoss : FactStatus
  deriving DecidableEq, Repr

/-- 第232条全分支三态评估（第1、2、4、5项解散必须清算，第3项合并分立无须清算；董事为统一法定清算义务人）。 -/
@[legal_model] def art232Evaluate (f : Art232LiquidationObligationFacts) : Art232Outcome :=
  let mandatory :=
    match f.cause with
    | .mergerOrDivision => false
    | .charterTermExpiredOrOtherGround | .shareholderResolution
    | .revokedClosedOrCancelled | .courtDissolutionArt231 => true
  let compOk := f.composedOfDirectors.or f.charterOrShareholdersSelectedOthers
  { liquidationMandatory := mandatory
    formationCompliant :=
      fsImplies (FactStatus.ofBool mandatory) (f.committeeFormedWithin15Days.and compOk)
    obligorLiableForLoss :=
      FactStatus.all
        [FactStatus.ofBool mandatory,
         f.obligorFailedTimelyLiquidationDuty,
         f.causedLossToCompanyOrCreditors] }

@[legal_model] def art232Model : LegalModel (Art232LiquidationObligationFacts → Art232Outcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 232, "1"⟩,
     "公司因本法第二百二十九条第一款第一项、第二项、第四项、第五项规定而解散的，应当清算。董事为公司清算义务人，应当在解散事由出现之日起十五日内组成清算组进行清算。"⟩
    "2023年修订统一将董事确定为有限公司与股份公司的法定清算义务人；第1、2、4、5项解散须在15日内组组清算（合并分立除外），清算组默认由董事组成（章程或股东会另选他人除外），清算义务人未及时履职致公司或债权人损失须担赔。"
    "不再将有限公司全体股东列为默认清算义务人，显著改变旧法第183条格局。"
    art232Evaluate
    (supporting :=
      [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 232, "2"⟩,
        "清算组由董事组成，但是公司章程另有规定或者股东会决议另选他人的除外。"⟩ "第232条第2款。",
       .related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 232, "3"⟩,
        "清算义务人未及时履行清算义务，给公司或者债权人造成损失的，应当承担赔偿责任。"⟩ "第232条第3款。"])
    (externalFacts := ["解散事由、15日内组组情况、清算组成员构成、迟延履职及损失事实。"])

theorem art232_liquidation_obligation_full_iff (f : Art232LiquidationObligationFacts) :
    ((art232Evaluate f).liquidationMandatory = true ↔ f.cause ≠ .mergerOrDivision) ∧
    ((art232Evaluate f).formationCompliant = .established ↔
      f.cause = .mergerOrDivision ∨
      (f.committeeFormedWithin15Days = .established ∧
       (f.composedOfDirectors = .established ∨ f.charterOrShareholdersSelectedOthers = .established))) ∧
    ((art232Evaluate f).formationCompliant = .negated ↔
      f.cause ≠ .mergerOrDivision ∧
      (f.committeeFormedWithin15Days = .negated ∨
       (f.composedOfDirectors = .negated ∧ f.charterOrShareholdersSelectedOthers = .negated))) ∧
    ((art232Evaluate f).obligorLiableForLoss = .established ↔
      f.cause ≠ .mergerOrDivision ∧
      f.obligorFailedTimelyLiquidationDuty = .established ∧
      f.causedLossToCompanyOrCreditors = .established) ∧
    ((art232Evaluate f).obligorLiableForLoss = .negated ↔
      f.cause = .mergerOrDivision ∨
      f.obligorFailedTimelyLiquidationDuty = .negated ∨
      f.causedLossToCompanyOrCreditors = .negated) := by
  unfold art232Evaluate
  cases f.cause <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [FactStatus.ofBool, (fsImplies_iff _ _).1, (fsImplies_iff _ _).2,
      FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
      fs_or_eq_established_iff, FactStatus.or_eq_negated_iff,
      FactStatus.all_eq_established_iff, fs_all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      exists_eq_or_imp, exists_eq_left, reduceCtorEq, ne_eq, not_false_eq_true,
      not_true_eq_false, true_and, false_and, true_or, false_or]

/-! ## 第233条：法院指定清算组（利害关系人及行政机关/登记机关双轨申请） -/

/-- 第233条强制指定清算组申请事实输入。 -/
@[legal_model] structure Art233CourtLiquidationFacts where
  cause : Art229DissolutionCause
  overdueFormingCommitteeOrNotLiquidating : FactStatus
  applicantIsInterestedParty : FactStatus
  applicantIsRevokingAuthorityOrRegistry : FactStatus
  deriving DecidableEq, Repr

/-- 第233条可向人民法院申请指定清算组三态判定。 -/
@[legal_model] def art233CanPetitionCourtCommittee (f : Art233CourtLiquidationFacts) : FactStatus :=
  let mandatory : FactStatus :=
    match f.cause with
    | .mergerOrDivision => .negated
    | .charterTermExpiredOrOtherGround | .shareholderResolution
    | .revokedClosedOrCancelled | .courtDissolutionArt231 => .established
  let para1Path :=
    FactStatus.all [mandatory, f.overdueFormingCommitteeOrNotLiquidating, f.applicantIsInterestedParty]
  let isCause4 : FactStatus :=
    match f.cause with
    | .revokedClosedOrCancelled => .established
    | _ => .negated
  let para2Path := isCause4.and f.applicantIsRevokingAuthorityOrRegistry
  para1Path.or para2Path

@[legal_model] def art233Model : LegalModel (Art233CourtLiquidationFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 233, "1"⟩,
     "公司依照前条第一款的规定应当清算，逾期不成立清算组进行清算或者成立清算组后不清算的，利害关系人可以申请人民法院指定有关人员组成清算组进行清算。人民法院应当受理该申请，并及时组织清算组进行清算。"⟩
    "逾期不成立清算组或成立后不清算的，利害关系人可申请法院指定清算组；因被吊销营业执照、责令关闭或被撤销解散的，作出决定部门或公司登记机关亦可直接申请法院指定清算组。"
    "2023年修订第1款将旧法“债权人”扩大为“利害关系人”并涵盖“成立清算组后不清算”，第2款新增行政机关及公司登记机关公益申请权。"
    art233CanPetitionCourtCommittee
    (supporting :=
      [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 233, "2"⟩,
        "公司因本法第二百二十九条第一款第四项的规定而解散的，作出吊销营业执照、责令关闭或者撤销决定的部门或者公司登记机关，可以申请人民法院指定有关人员组成清算组进行清算。"⟩
        "第233条第2款赋予行政决定部门与公司登记机关强制清算申请权。"])
    (externalFacts := ["解散事由、逾期未成立或成立后不清算事实及申请人身份。"])

theorem art233_court_liquidation_iff (f : Art233CourtLiquidationFacts) :
    (art233CanPetitionCourtCommittee f = .established ↔
      (f.cause ≠ .mergerOrDivision ∧
       f.overdueFormingCommitteeOrNotLiquidating = .established ∧
       f.applicantIsInterestedParty = .established) ∨
      (f.cause = .revokedClosedOrCancelled ∧
       f.applicantIsRevokingAuthorityOrRegistry = .established)) ∧
    (art233CanPetitionCourtCommittee f = .negated ↔
      (f.cause = .mergerOrDivision ∨
       f.overdueFormingCommitteeOrNotLiquidating = .negated ∨
       f.applicantIsInterestedParty = .negated) ∧
      (f.cause ≠ .revokedClosedOrCancelled ∨
       f.applicantIsRevokingAuthorityOrRegistry = .negated)) := by
  unfold art233CanPetitionCourtCommittee
  cases f.cause <;> constructor
  all_goals
    simp only [fs_or_eq_established_iff, FactStatus.or_eq_negated_iff,
      FactStatus.all_eq_established_iff, fs_all_eq_negated_iff,
      FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      exists_eq_or_imp, exists_eq_left, reduceCtorEq, ne_eq, not_false_eq_true,
      not_true_eq_false, true_and, false_and, true_or, false_or]

/-! ## 第234条：清算组七项法定职权 -/

/-- 第234条明列的清算组七项法定职权。 -/
@[legal_model, legal_non_action] inductive Art234LiquidationPower where
  | inventoryAssetsAndPrepareStatements
  | notifyAndAnnounceCreditors
  | handleUnfinishedLiquidationBusiness
  | settleTaxes
  | clearClaimsAndDebts
  | distributeResidualProperty
  | representCompanyInCivilLitigation
  deriving DecidableEq, Repr

@[legal_model] def art234Powers : LegalModel (List Art234LiquidationPower) :=
  LegalModel.ofAtoms
    (Reading.literal
      ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 234, "1"⟩,
       "清算组在清算期间行使下列职权："⟩
      "第234条明列清算组在清算期间的七项法定职权。"
      "第6项剩余财产分配须严格遵守第236条清偿顺位前置条件。"
      (supporting :=
        [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 234, "1.1"⟩,
          "（一）清理公司财产，分别编制资产负债表和财产清单；"⟩ "第234条第1款第1项。",
         .related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 234, "1.2"⟩,
          "（二）通知、公告债权人；"⟩ "第234条第1款第2项。",
         .related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 234, "1.3"⟩,
          "（三）处理与清算有关的公司未了结的业务；"⟩ "第234条第1款第3项。",
         .related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 234, "1.4"⟩,
          "（四）清缴所欠税款以及清算过程中产生的税款；"⟩ "第234条第1款第4项。",
         .related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 234, "1.5"⟩,
          "（五）清理债权、债务；"⟩ "第234条第1款第5项。",
         .related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 234, "1.6"⟩,
          "（六）分配公司清偿债务后的剩余财产；"⟩ "第234条第1款第6项。",
         .related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 234, "1.7"⟩,
          "（七）代表公司参与民事诉讼活动。"⟩ "第234条第1款第7项。"]))
    [("清理公司财产，分别编制资产负债表和财产清单", .inventoryAssetsAndPrepareStatements),
     ("通知、公告债权人", .notifyAndAnnounceCreditors),
     ("处理与清算有关的公司未了结的业务", .handleUnfinishedLiquidationBusiness),
     ("清缴所欠税款以及清算过程中产生的税款", .settleTaxes),
     ("清理债权、债务", .clearClaimsAndDebts),
     ("分配公司清偿债务后的剩余财产", .distributeResidualProperty),
     ("代表公司参与民事诉讼活动", .representCompanyInCivilLitigation)]

@[legal_model] def art234PowersMapping : LegalModel.EnumerationMapping art234Powers :=
  art234Powers.mapAtoms
    [("清理公司财产，分别编制资产负债表和财产清单", .inventoryAssetsAndPrepareStatements),
     ("通知、公告债权人", .notifyAndAnnounceCreditors),
     ("处理与清算有关的公司未了结的业务", .handleUnfinishedLiquidationBusiness),
     ("清缴所欠税款以及清算过程中产生的税款", .settleTaxes),
     ("清理债权、债务", .clearClaimsAndDebts),
     ("分配公司清偿债务后的剩余财产", .distributeResidualProperty),
     ("代表公司参与民事诉讼活动", .representCompanyInCivilLitigation)]

/-- 第234条清算组行使法定职权事实输入。 -/
@[legal_model] structure Art234PowerExerciseFacts where
  isDuringLiquidation : FactStatus
  power : Art234LiquidationPower
  exercisedByLiquidationCommittee : FactStatus
  deriving DecidableEq, Repr

/-- 第234条职权行使适格三态判定。 -/
@[legal_model] def art234PowerAuthorized (f : Art234PowerExerciseFacts) : FactStatus :=
  let covered : FactStatus :=
    match f.power with
    | .inventoryAssetsAndPrepareStatements | .notifyAndAnnounceCreditors
    | .handleUnfinishedLiquidationBusiness | .settleTaxes | .clearClaimsAndDebts
    | .distributeResidualProperty | .representCompanyInCivilLitigation => .established
  FactStatus.all [f.isDuringLiquidation, covered, f.exercisedByLiquidationCommittee]

@[legal_model] def art234Model : LegalModel (Art234PowerExerciseFacts → FactStatus) :=
  art234Powers.withExpected art234PowerAuthorized
    "清算期间由依法组成的清算组行使第234条所列七项法定清算职权。"
    "清算组不得超越清算目的开展与清算无关的经营活动（第236条第3款）。"

theorem art234_liquidation_power_iff (f : Art234PowerExerciseFacts) :
    (art234PowerAuthorized f = .established ↔
      f.isDuringLiquidation = .established ∧ f.exercisedByLiquidationCommittee = .established) ∧
    (art234PowerAuthorized f = .negated ↔
      f.isDuringLiquidation = .negated ∨ f.exercisedByLiquidationCommittee = .negated) := by
  unfold art234PowerAuthorized
  have hc :
      (match f.power with
       | .inventoryAssetsAndPrepareStatements | .notifyAndAnnounceCreditors
       | .handleUnfinishedLiquidationBusiness | .settleTaxes | .clearClaimsAndDebts
       | .distributeResidualProperty | .representCompanyInCivilLitigation => FactStatus.established) =
      .established := by
    cases f.power <;> rfl
  rw [hc]
  constructor
  · simp only [FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, true_and]
  · simp only [fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, reduceCtorEq, false_or]

/-! ## 第235条：清算组10日通知/60日公告、30日/45日债权申报与申报期禁止清偿 -/

/-- 第235条清算通知公告与债权申报事实输入。 -/
@[legal_model] structure Art235LiquidationNoticeFacts where
  daysToNotifyCreditors : Nat
  daysToPublishAnnouncement : Nat
  creditorReceivedNotice : FactStatus
  daysSinceNoticeReceipt : Nat
  daysSinceAnnouncement : Nat
  claimExplainedWithProofAndRegistered : FactStatus
  paidCreditorDuringFilingPeriod : FactStatus
  deriving DecidableEq, Repr

/-- 第235条通知公告合规、债权申报及时有效与申报期禁偿合规结果。 -/
@[legal_model] structure Art235Outcome where
  noticeAndAnnouncementCompliant : Bool
  claimFilingTimelyAndRegistered : FactStatus
  moratoriumObserved : FactStatus
  deriving DecidableEq, Repr

/-- 第235条全分支评估（注意公告期限为60日，宽于合并/分立/减资的30日；申报期间严禁对债权人进行清偿）。 -/
@[legal_model] def art235Evaluate (f : Art235LiquidationNoticeFacts) : Art235Outcome :=
  let timely :=
    (f.creditorReceivedNotice.and (FactStatus.ofBool (decide (f.daysSinceNoticeReceipt ≤ 30)))).or
    (f.creditorReceivedNotice.not.and (FactStatus.ofBool (decide (f.daysSinceAnnouncement ≤ 45))))
  { noticeAndAnnouncementCompliant :=
      decide (f.daysToNotifyCreditors ≤ 10 ∧ f.daysToPublishAnnouncement ≤ 60)
    claimFilingTimelyAndRegistered := timely.and f.claimExplainedWithProofAndRegistered
    moratoriumObserved := f.paidCreditorDuringFilingPeriod.not }

@[legal_model] def art235Model : LegalModel (Art235LiquidationNoticeFacts → Art235Outcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 235, "1"⟩,
     "清算组应当自成立之日起十日内通知债权人，并于六十日内在报纸上或者国家企业信用信息公示系统公告。债权人应当自接到通知之日起三十日内，未接到通知的自公告之日起四十五日内，向清算组申报其债权。"⟩
    "清算组须自成立起10日内通知债权人、60日内公告；债权人接到通知30日内或未接到通知自公告45日内说明事项并附证明材料申报债权、清算组登记；申报债权期间严禁对债权人清偿。"
    "清算公告期为60日，与第220/222/224条合并/分立/减资的30日公告期形成制度区分。"
    art235Evaluate
    (supporting :=
      [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 235, "2"⟩,
        "债权人申报债权，应当说明债权的有关事项，并提供证明材料。清算组应当对债权进行登记。"⟩ "第235条第2款。",
       .related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 235, "3"⟩,
        "在申报债权期间，清算组不得对债权人进行清偿。"⟩ "第235条第3款。"])
    (externalFacts := ["通知与公告天数、债权人是否接到通知及申报天数、证明登记与申报期清偿事实。"])

theorem art235_liquidation_notice_full_iff (f : Art235LiquidationNoticeFacts) :
    ((art235Evaluate f).noticeAndAnnouncementCompliant = true ↔
      f.daysToNotifyCreditors ≤ 10 ∧ f.daysToPublishAnnouncement ≤ 60) ∧
    ((art235Evaluate f).claimFilingTimelyAndRegistered = .established ↔
      ((f.creditorReceivedNotice = .established ∧ f.daysSinceNoticeReceipt ≤ 30) ∨
       (f.creditorReceivedNotice = .negated ∧ f.daysSinceAnnouncement ≤ 45)) ∧
      f.claimExplainedWithProofAndRegistered = .established) ∧
    ((art235Evaluate f).claimFilingTimelyAndRegistered = .negated ↔
      ((f.creditorReceivedNotice = .negated ∨ 30 < f.daysSinceNoticeReceipt) ∧
       (f.creditorReceivedNotice = .established ∨ 45 < f.daysSinceAnnouncement)) ∨
      f.claimExplainedWithProofAndRegistered = .negated) ∧
    ((art235Evaluate f).moratoriumObserved = .established ↔
      f.paidCreditorDuringFilingPeriod = .negated) ∧
    ((art235Evaluate f).moratoriumObserved = .negated ↔
      f.paidCreditorDuringFilingPeriod = .established) := by
  unfold art235Evaluate
  refine ⟨by simp, ?_, ?_, (fs_not_iff _).1, (fs_not_iff _).2⟩
  · simp only [FactStatus.and_eq_established_iff, fs_or_eq_established_iff,
      (fs_ofBool_iff _).1, decide_eq_true_eq, (fs_not_iff _).1]
  · simp only [fs_and_eq_negated_iff, FactStatus.or_eq_negated_iff,
      (fs_ofBool_iff _).2, decide_eq_false_iff_not, Nat.not_le, (fs_not_iff _).2]

/-! ## 第236条：清算方案确认、四级清偿顺位与禁止无关经营及提前分配 -/

/-- 第236条清算分配与经营限制事实输入。 -/
@[legal_model] structure Art236LiquidationWaterfallFacts where
  planConfirmedByShareholdersOrCourt : FactStatus
  paidLiquidationExpensesAndEmployeeClaims : FactStatus
  paidUnpaidTaxes : FactStatus
  paidCompanyDebts : FactStatus
  distributedResidualByContributionOrShareRatio : FactStatus
  conductedUnrelatedBusinessDuringLiquidation : FactStatus
  distributedToShareholdersBeforeFullDischarge : FactStatus
  deriving DecidableEq, Repr

/-- 第236条合规三态判定。 -/
@[legal_model] def art236Compliant (f : Art236LiquidationWaterfallFacts) : FactStatus :=
  FactStatus.all
    [f.planConfirmedByShareholdersOrCourt,
     f.paidLiquidationExpensesAndEmployeeClaims,
     f.paidUnpaidTaxes,
     f.paidCompanyDebts,
     f.distributedResidualByContributionOrShareRatio,
     f.conductedUnrelatedBusinessDuringLiquidation.not,
     f.distributedToShareholdersBeforeFullDischarge.not]

@[legal_model] def art236Model : LegalModel (Art236LiquidationWaterfallFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 236, "2"⟩,
     "公司财产在分别支付清算费用、职工的工资、社会保险费用和法定补偿金，缴纳所欠税款，清偿公司债务后的剩余财产，有限责任公司按照股东的出资比例分配，股份有限公司按照股东持有的股份比例分配。"⟩
    "清算方案须报股东会或法院确认；公司财产须依次支付清算费用/职工工资社保补偿金→所欠税款→公司债务后，剩余财产方按出资或持股比例分配；清算期间不得开展与清算无关的经营活动，未清偿前严禁向股东分配。"
    "提前向股东分配同时触发第256条行政罚款。"
    art236Compliant
    (supporting :=
      [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 236, "1"⟩,
        "清算组在清理公司财产、编制资产负债表和财产清单后，应当制订清算方案，并报股东会或者人民法院确认。"⟩ "第236条第1款。",
       .related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 236, "3"⟩,
        "清算期间，公司存续，但不得开展与清算无关的经营活动。公司财产在未依照前款规定清偿前，不得分配给股东。"⟩ "第236条第3款。"])
    (externalFacts := ["清算方案确认、各级顺位清偿完成状态、剩余财产分配比例、无关经营及提前分配事实。"])

theorem art236_liquidation_waterfall_iff (f : Art236LiquidationWaterfallFacts) :
    (art236Compliant f = .established ↔
      f.planConfirmedByShareholdersOrCourt = .established ∧
      f.paidLiquidationExpensesAndEmployeeClaims = .established ∧
      f.paidUnpaidTaxes = .established ∧
      f.paidCompanyDebts = .established ∧
      f.distributedResidualByContributionOrShareRatio = .established ∧
      f.conductedUnrelatedBusinessDuringLiquidation = .negated ∧
      f.distributedToShareholdersBeforeFullDischarge = .negated) ∧
    (art236Compliant f = .negated ↔
      f.planConfirmedByShareholdersOrCourt = .negated ∨
      f.paidLiquidationExpensesAndEmployeeClaims = .negated ∨
      f.paidUnpaidTaxes = .negated ∨
      f.paidCompanyDebts = .negated ∨
      f.distributedResidualByContributionOrShareRatio = .negated ∨
      f.conductedUnrelatedBusinessDuringLiquidation = .established ∨
      f.distributedToShareholdersBeforeFullDischarge = .established) := by
  unfold art236Compliant
  constructor
  · simp only [FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, (fs_not_iff _).1]
  · simp only [fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, (fs_not_iff _).2]

/-! ## 第237条：资不抵债申请破产清算与事务移交破产管理人 -/

/-- 第237条破产转轨事实输入（金额单位：分）。 -/
@[legal_model] structure Art237BankruptcyTransitionFacts where
  assetsAndInventoryPrepared : FactStatus
  companyAssetsFen : Nat
  totalDebtsFen : Nat
  filedBankruptcyLiquidationWithCourt : FactStatus
  courtAcceptedBankruptcyFiling : FactStatus
  handedOverToBankruptcyAdministrator : FactStatus
  deriving DecidableEq, Repr

/-- 第237条资不抵债判定与合规结果。 -/
@[legal_model] structure Art237Outcome where
  mustFileBankruptcy : FactStatus
  transitionCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第237条三态评估（财产不足清偿债务即 `assetsFen < debtsFen`）。 -/
@[legal_model] def art237Evaluate (f : Art237BankruptcyTransitionFacts) : Art237Outcome :=
  let insolvent :=
    f.assetsAndInventoryPrepared.and (FactStatus.ofBool (decide (f.companyAssetsFen < f.totalDebtsFen)))
  { mustFileBankruptcy := insolvent
    transitionCompliant :=
      (fsImplies insolvent f.filedBankruptcyLiquidationWithCourt).and
      (fsImplies f.courtAcceptedBankruptcyFiling f.handedOverToBankruptcyAdministrator) }

@[legal_model] def art237Model : LegalModel (Art237BankruptcyTransitionFacts → Art237Outcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 237, "1"⟩,
     "清算组在清理公司财产、编制资产负债表和财产清单后，发现公司财产不足清偿债务的，应当依法向人民法院申请破产清算。"⟩
    "清算组经盘点发现公司财产不足清偿债务（严格小于）时须依法向法院申请破产清算；法院受理破产申请后清算组须将清算事务移交法院指定的破产管理人。"
    "2023年修订将旧法“申请宣告破产”调整为“申请破产清算”，且移交对象明确为“人民法院指定的破产管理人”。"
    art237Evaluate
    (supporting :=
      [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 237, "2"⟩,
        "人民法院受理破产申请后，清算组应当将清算事务移交给人民法院指定的破产管理人。"⟩ "第237条第2款。"])
    (externalFacts := ["资产清单编制、财产与债务净额、破产申请及法院受理后事务移交状态。"])

theorem art237_bankruptcy_transition_full_iff (f : Art237BankruptcyTransitionFacts) :
    ((art237Evaluate f).mustFileBankruptcy = .established ↔
      f.assetsAndInventoryPrepared = .established ∧ f.companyAssetsFen < f.totalDebtsFen) ∧
    ((art237Evaluate f).mustFileBankruptcy = .negated ↔
      f.assetsAndInventoryPrepared = .negated ∨ f.totalDebtsFen ≤ f.companyAssetsFen) ∧
    ((art237Evaluate f).transitionCompliant = .established ↔
      ((art237Evaluate f).mustFileBankruptcy = .negated ∨ f.filedBankruptcyLiquidationWithCourt = .established) ∧
      (f.courtAcceptedBankruptcyFiling = .negated ∨ f.handedOverToBankruptcyAdministrator = .established)) ∧
    ((art237Evaluate f).transitionCompliant = .negated ↔
      ((art237Evaluate f).mustFileBankruptcy = .established ∧ f.filedBankruptcyLiquidationWithCourt = .negated) ∨
      (f.courtAcceptedBankruptcyFiling = .established ∧ f.handedOverToBankruptcyAdministrator = .negated)) := by
  unfold art237Evaluate
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [FactStatus.and_eq_established_iff, (fs_ofBool_iff _).1, decide_eq_true_eq]
  · rw [fs_and_eq_negated_iff, (fs_ofBool_iff _).2, decide_eq_false_iff_not, Nat.not_lt]
  · rw [FactStatus.and_eq_established_iff, (fsImplies_iff _ _).1, (fsImplies_iff _ _).1]
  · rw [fs_and_eq_negated_iff, (fsImplies_iff _ _).2, (fsImplies_iff _ _).2]

/-! ## 第238条：清算组成员忠实勤勉义务与归责标准不对称（对公司怠于履职 vs 对债权人故意/重大过失） -/

/-- 第238条清算组成员责任事实输入。 -/
@[legal_model] structure Art238CommitteeLiabilityFacts where
  derelictInLiquidationDuty : FactStatus
  hadIntentOrGrossNegligence : FactStatus
  causedLossToCompany : FactStatus
  causedLossToCreditors : FactStatus
  deriving DecidableEq, Repr

/-- 第238条对公司赔偿与对债权人赔偿双轨结果。 -/
@[legal_model] structure Art238Outcome where
  liableToCompany : FactStatus
  liableToCreditors : FactStatus
  deriving DecidableEq, Repr

/-- 第238条三态评估：对公司只需“怠于履行清算职责”造成损失即赔；对债权人则须“因故意或者重大过失”造成损失方赔。 -/
@[legal_model] def art238Evaluate (f : Art238CommitteeLiabilityFacts) : Art238Outcome :=
  { liableToCompany := f.derelictInLiquidationDuty.and f.causedLossToCompany
    liableToCreditors := f.hadIntentOrGrossNegligence.and f.causedLossToCreditors }

@[legal_model] def art238Model : LegalModel (Art238CommitteeLiabilityFacts → Art238Outcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 238, "1"⟩,
     "清算组成员履行清算职责，负有忠实义务和勤勉义务。"⟩
    "2023年修订明确清算组成员负忠实与勤勉义务，并区分内外归责门槛：怠于履行清算职责给公司造成损失即应赔偿，而给债权人造成损失须因故意或重大过失方承担赔偿责任。"
    "一般过失怠于履职同时造成公司与债权人损失时，出现对公司应赔、对债权人不直接触发本条赔偿的显性归责不对称。"
    art238Evaluate
    (supporting :=
      [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 238, "2"⟩,
        "清算组成员怠于履行清算职责，给公司造成损失的，应当承担赔偿责任；因故意或者重大过失给债权人造成损失的，应当承担赔偿责任。"⟩
        "第238条第2款确立内外有别的过错归责门槛。"])
    (externalFacts := ["是否怠于履行清算职责、是否存在故意或重大过失、对公司与债权人的损失事实。"])

theorem art238_committee_liability_full_iff (f : Art238CommitteeLiabilityFacts) :
    ((art238Evaluate f).liableToCompany = .established ↔
      f.derelictInLiquidationDuty = .established ∧ f.causedLossToCompany = .established) ∧
    ((art238Evaluate f).liableToCompany = .negated ↔
      f.derelictInLiquidationDuty = .negated ∨ f.causedLossToCompany = .negated) ∧
    ((art238Evaluate f).liableToCreditors = .established ↔
      f.hadIntentOrGrossNegligence = .established ∧ f.causedLossToCreditors = .established) ∧
    ((art238Evaluate f).liableToCreditors = .negated ↔
      f.hadIntentOrGrossNegligence = .negated ∨ f.causedLossToCreditors = .negated) := by
  unfold art238Evaluate
  exact ⟨FactStatus.and_eq_established_iff _ _, fs_and_eq_negated_iff _ _,
         FactStatus.and_eq_established_iff _ _, fs_and_eq_negated_iff _ _⟩

/-- 第238条内外归责门槛不对称见证：清算组成员一般过失怠于履职且无故意/重大过失，同时造成公司与债权人损失时，对公司负赔偿责任而对债权人不直接触发本条赔偿责任。 -/
theorem art238_ordinary_dereliction_asymmetry :
    let f : Art238CommitteeLiabilityFacts := ⟨.established, .negated, .established, .established⟩
    (art238Evaluate f).liableToCompany = .established ∧
    (art238Evaluate f).liableToCreditors = .negated := by
  decide

/-! ## 第239条至第242条：普通注销、简易注销、强制注销（精确3年公历）与破产清算转致 -/

/-- 第239条普通清算注销事实输入。 -/
@[legal_model] structure Art239DeregistrationFacts where
  liquidationEnded : FactStatus
  reportPreparedAndConfirmedByShareholdersOrCourt : FactStatus
  submittedToRegistryForDeregistration : FactStatus
  deriving DecidableEq, Repr

/-- 第239条合规三态判定。 -/
@[legal_model] def art239Compliant (f : Art239DeregistrationFacts) : FactStatus :=
  fsImplies f.liquidationEnded
    (f.reportPreparedAndConfirmedByShareholdersOrCourt.and f.submittedToRegistryForDeregistration)

@[legal_model] def art239Model : LegalModel (Art239DeregistrationFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 239, "1"⟩,
     "公司清算结束后，清算组应当制作清算报告，报股东会或者人民法院确认，并报送公司登记机关，申请注销公司登记。"⟩
    "清算结束后清算组须制作清算报告、报股东会或法院确认，并报送公司登记机关申请注销登记。"
    "2023年修订删除旧法“公告公司终止”表述，以登记机关注销为准。"
    art239Compliant
    (externalFacts := ["清算结束、清算报告确认及注销申请报送情况。"])

theorem art239_deregistration_iff (f : Art239DeregistrationFacts) :
    (art239Compliant f = .established ↔
      f.liquidationEnded = .negated ∨
      (f.reportPreparedAndConfirmedByShareholdersOrCourt = .established ∧
       f.submittedToRegistryForDeregistration = .established)) ∧
    (art239Compliant f = .negated ↔
      f.liquidationEnded = .established ∧
      (f.reportPreparedAndConfirmedByShareholdersOrCourt = .negated ∨
       f.submittedToRegistryForDeregistration = .negated)) := by
  unfold art239Compliant
  constructor
  · rw [(fsImplies_iff _ _).1, FactStatus.and_eq_established_iff]
  · rw [(fsImplies_iff _ _).2, fs_and_eq_negated_iff]

/-- 第240条简易注销事实输入。 -/
@[legal_model] structure Art240SimpleDeregistrationFacts where
  noDebtIncurredOrAllDebtsPaid : FactStatus
  unanimousShareholderCommitment : FactStatus
  necipsNoticeDays : Nat
  noObjectionAfterNotice : FactStatus
  daysToApplyAfterNoticeExpiry : Nat
  shareholderCommitmentFalse : FactStatus
  deriving DecidableEq, Repr

/-- 第240条简易注销适格性与承诺不实连带责任结果。 -/
@[legal_model] structure Art240Outcome where
  simpleDeregistrationEligible : FactStatus
  shareholdersJointlyLiableForPreDeregistrationDebts : FactStatus
  deriving DecidableEq, Repr

/-- 第240条全分支评估（公告期不少于20日，届满无异议后20日内申请；承诺不实承担注销前债务连带责任）。 -/
@[legal_model] def art240Evaluate (f : Art240SimpleDeregistrationFacts) : Art240Outcome :=
  { simpleDeregistrationEligible :=
      FactStatus.all
        [f.noDebtIncurredOrAllDebtsPaid,
         f.unanimousShareholderCommitment,
         FactStatus.ofBool (decide (20 ≤ f.necipsNoticeDays)),
         f.noObjectionAfterNotice,
         FactStatus.ofBool (decide (f.daysToApplyAfterNoticeExpiry ≤ 20))]
    shareholdersJointlyLiableForPreDeregistrationDebts :=
      f.unanimousShareholderCommitment.and f.shareholderCommitmentFalse }

@[legal_model] def art240Model : LegalModel (Art240SimpleDeregistrationFacts → Art240Outcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 240, "1"⟩,
     "公司在存续期间未产生债务，或者已清偿全部债务的，经全体股东承诺，可以按照规定通过简易程序注销公司登记。"⟩
    "2023年修订创设简易注销制度：无债或已清偿全部债务且经全体股东承诺，经国家企业信用信息公示系统公告不少于20日且届满无异议的，可在20日内申请简易注销；股东承诺不实的对注销前债务承担连带责任。"
    "两处20日期限分别采用精确自然日 `20 ≤ noticeDays`（不少于20日）与 `applyDays ≤ 20`（20日内）。"
    art240Evaluate
    (supporting :=
      [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 240, "2"⟩,
        "通过简易程序注销公司登记，应当通过国家企业信用信息公示系统予以公告，公告期限不少于二十日。公告期限届满后，未有异议的，公司可以在二十日内向公司登记机关申请注销公司登记。"⟩ "第240条第2款。",
       .related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 240, "3"⟩,
        "公司通过简易程序注销公司登记，股东对本条第一款规定的内容承诺不实的，应当对注销登记前的债务承担连带责任。"⟩ "第240条第3款。"])
    (externalFacts := ["债务清偿状态、全体股东承诺及其真实性、公告天数、异议及届满后申请天数。"])

theorem art240_simple_deregistration_full_iff (f : Art240SimpleDeregistrationFacts) :
    ((art240Evaluate f).simpleDeregistrationEligible = .established ↔
      f.noDebtIncurredOrAllDebtsPaid = .established ∧
      f.unanimousShareholderCommitment = .established ∧
      20 ≤ f.necipsNoticeDays ∧
      f.noObjectionAfterNotice = .established ∧
      f.daysToApplyAfterNoticeExpiry ≤ 20) ∧
    ((art240Evaluate f).simpleDeregistrationEligible = .negated ↔
      f.noDebtIncurredOrAllDebtsPaid = .negated ∨
      f.unanimousShareholderCommitment = .negated ∨
      f.necipsNoticeDays < 20 ∨
      f.noObjectionAfterNotice = .negated ∨
      20 < f.daysToApplyAfterNoticeExpiry) ∧
    ((art240Evaluate f).shareholdersJointlyLiableForPreDeregistrationDebts = .established ↔
      f.unanimousShareholderCommitment = .established ∧ f.shareholderCommitmentFalse = .established) ∧
    ((art240Evaluate f).shareholdersJointlyLiableForPreDeregistrationDebts = .negated ↔
      f.unanimousShareholderCommitment = .negated ∨ f.shareholderCommitmentFalse = .negated) := by
  unfold art240Evaluate
  refine ⟨?_, ?_, FactStatus.and_eq_established_iff _ _, fs_and_eq_negated_iff _ _⟩
  · simp only [FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, (fs_ofBool_iff _).1, decide_eq_true_eq]
  · simp only [fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, (fs_ofBool_iff _).2, decide_eq_false_iff_not, Nat.not_le]

/-- 第241条强制注销“满三年”精确公历判定（`addYearsClamped? sanctionDate 3 ≤ checkDate`；非法日期失败关闭返回 `.undetermined`）。 -/
@[legal_model] def art241ReachedThreeYears (sanctionDate checkDate : Ymd) : FactStatus :=
  if !sanctionDate.valid || !checkDate.valid then .undetermined
  else
    match sanctionDate.addYearsClamped? 3 with
    | none => .undetermined
    | some thresholdDate => FactStatus.ofBool (thresholdDate.le checkDate)

/-- 第241条强制注销事实输入。 -/
@[legal_model] structure Art241CompulsoryDeregistrationFacts where
  revokedClosedOrCancelled : FactStatus
  sanctionDate : Ymd
  checkDate : Ymd
  appliedForDeregistrationWithin3Years : FactStatus
  necipsNoticeDays : Nat
  noObjectionAfterNotice : FactStatus
  deriving DecidableEq, Repr

/-- 第241条登记机关可强制注销与原责任不受影响综合结果。 -/
@[legal_model] structure Art241Outcome where
  registryMayDeregister : FactStatus
  originalLiabilitiesUnaffected : Bool
  deriving DecidableEq, Repr

/-- 第241条全分支三态评估（吊销/关闭/撤销满3年未申请注销 + 公告不少于60日 + 无异议；原股东与清算义务人责任恒不受影响）。 -/
@[legal_model] def art241Evaluate (f : Art241CompulsoryDeregistrationFacts) : Art241Outcome :=
  { registryMayDeregister :=
      FactStatus.all
        [f.revokedClosedOrCancelled,
         art241ReachedThreeYears f.sanctionDate f.checkDate,
         f.appliedForDeregistrationWithin3Years.not,
         FactStatus.ofBool (decide (60 ≤ f.necipsNoticeDays)),
         f.noObjectionAfterNotice]
    originalLiabilitiesUnaffected := true }

@[legal_model] def art241Model : LegalModel (Art241CompulsoryDeregistrationFacts → Art241Outcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 241, "1"⟩,
     "公司被吊销营业执照、责令关闭或者被撤销，满三年未向公司登记机关申请注销公司登记的，公司登记机关可以通过国家企业信用信息公示系统予以公告，公告期限不少于六十日。公告期限届满后，未有异议的，公司登记机关可以注销公司登记。"⟩
    "2023年修订创设强制注销制度：吊销、责令关闭或撤销满3年精确公历未申请注销，经公示系统公告不少于60日且无异议的，登记机关可依职权注销；但原公司股东、清算义务人的责任恒不受影响。"
    "满3年使用 `Ymd.addYearsClamped? 3` 精确公历计算，无1095天近似。"
    art241Evaluate
    (supporting :=
      [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 241, "2"⟩,
        "依照前款规定注销公司登记的，原公司股东、清算义务人的责任不受影响。"⟩
        "第241条第2款明文保留原股东与清算义务人法律责任。"])
    (externalFacts := ["行政处罚日期、核查日期、未申请注销状态、公告天数及异议情况。"])

theorem art241_three_years_full_characterization (s c : Ymd) :
    (art241ReachedThreeYears s c = .established ↔
      s.valid = true ∧ c.valid = true ∧
      ∃ t, s.addYearsClamped? 3 = some t ∧ t.le c = true) ∧
    (art241ReachedThreeYears s c = .negated ↔
      s.valid = true ∧ c.valid = true ∧
      ∃ t, s.addYearsClamped? 3 = some t ∧ t.le c = false) ∧
    (art241ReachedThreeYears s c = .undetermined ↔
      s.valid = false ∨ c.valid = false ∨ s.addYearsClamped? 3 = none) := by
  unfold art241ReachedThreeYears
  cases hs : s.valid <;> cases hc : c.valid
  · simp
  · simp
  · simp
  · simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, true_and]
    cases ht : s.addYearsClamped? 3 with
    | none => simp
    | some t =>
      cases hle : t.le c <;> simp [FactStatus.ofBool, hle]

theorem art241_compulsory_deregistration_full_iff (f : Art241CompulsoryDeregistrationFacts) :
    ((art241Evaluate f).registryMayDeregister = .established ↔
      f.revokedClosedOrCancelled = .established ∧
      art241ReachedThreeYears f.sanctionDate f.checkDate = .established ∧
      f.appliedForDeregistrationWithin3Years = .negated ∧
      60 ≤ f.necipsNoticeDays ∧
      f.noObjectionAfterNotice = .established) ∧
    ((art241Evaluate f).registryMayDeregister = .negated ↔
      f.revokedClosedOrCancelled = .negated ∨
      art241ReachedThreeYears f.sanctionDate f.checkDate = .negated ∨
      f.appliedForDeregistrationWithin3Years = .established ∨
      f.necipsNoticeDays < 60 ∨
      f.noObjectionAfterNotice = .negated) ∧
    (art241Evaluate f).originalLiabilitiesUnaffected = true := by
  unfold art241Evaluate
  refine ⟨?_, ?_, rfl⟩
  · simp only [FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, (fs_not_iff _).1, (fs_ofBool_iff _).1, decide_eq_true_eq]
  · simp only [fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, (fs_not_iff _).2, (fs_ofBool_iff _).2,
      decide_eq_false_iff_not, Nat.not_le]

/-- 第242条破产清算法律适用转致事实输入。 -/
@[legal_model] structure Art242BankruptcyLawReferralFacts where
  declaredBankruptLawfully : FactStatus
  liquidatedUnderEnterpriseBankruptcyLaw : FactStatus
  deriving DecidableEq, Repr

/-- 第242条合规三态判定。 -/
@[legal_model] def art242Compliant (f : Art242BankruptcyLawReferralFacts) : FactStatus :=
  fsImplies f.declaredBankruptLawfully f.liquidatedUnderEnterpriseBankruptcyLaw

@[legal_model] def art242Model : LegalModel (Art242BankruptcyLawReferralFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 242, "1"⟩,
     "公司被依法宣告破产的，依照有关企业破产的法律实施破产清算。"⟩
    "公司被依法宣告破产时，破产清算程序转致适用《企业破产法》等相关法律。"
    "属跨法转致条款，具体破产管理人、债权人会议及清偿顺位见《企业破产法》。"
    art242Compliant
    (externalFacts := ["公司是否已被依法宣告破产及是否依企业破产法律实施破产清算。"])

theorem art242_bankruptcy_referral_iff (f : Art242BankruptcyLawReferralFacts) :
    (art242Compliant f = .established ↔
      f.declaredBankruptLawfully = .negated ∨
      f.liquidatedUnderEnterpriseBankruptcyLaw = .established) ∧
    (art242Compliant f = .negated ↔
      f.declaredBankruptLawfully = .established ∧
      f.liquidatedUnderEnterpriseBankruptcyLaw = .negated) := by
  unfold art242Compliant
  exact fsImplies_iff _ _

/-! ## 第243条至第249条：外国公司的分支机构 -/

/-- 第243条外国公司定义事实输入。 -/
@[legal_model] structure Art243ForeignCompanyFacts where
  incorporatedUnderForeignLaw : FactStatus
  incorporatedOutsidePrcTerritory : FactStatus
  deriving DecidableEq, Repr

/-- 第243条外国公司身份三态判定。 -/
@[legal_model] def art243IsForeignCompany (f : Art243ForeignCompanyFacts) : FactStatus :=
  f.incorporatedUnderForeignLaw.and f.incorporatedOutsidePrcTerritory

@[legal_model] def art243Model : LegalModel (Art243ForeignCompanyFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 243, "1"⟩,
     "本法所称外国公司，是指依照外国法律在中华人民共和国境外设立的公司。"⟩
    "外国公司须同时满足依照外国法律且在中华人民共和国境外设立两项要件。"
    "区别于在中国境内依中国法律设立的外商投资企业。"
    art243IsForeignCompany
    (externalFacts := ["设立准据法及设立登记地。"])

theorem art243_foreign_company_iff (f : Art243ForeignCompanyFacts) :
    (art243IsForeignCompany f = .established ↔
      f.incorporatedUnderForeignLaw = .established ∧ f.incorporatedOutsidePrcTerritory = .established) ∧
    (art243IsForeignCompany f = .negated ↔
      f.incorporatedUnderForeignLaw = .negated ∨ f.incorporatedOutsidePrcTerritory = .negated) := by
  unfold art243IsForeignCompany
  exact ⟨FactStatus.and_eq_established_iff _ _, fs_and_eq_negated_iff _ _⟩

/-- 第244条外国公司境内分支机构设立审批与登记事实输入。 -/
@[legal_model] structure Art244BranchEstablishmentFacts where
  appliedToChineseCompetentAuthorityWithCharterAndCert : FactStatus
  approvedByCompetentAuthority : FactStatus
  registeredWithCompanyRegistryAndLicensed : FactStatus
  deriving DecidableEq, Repr

/-- 第244条设立合规三态判定。 -/
@[legal_model] def art244EstablishmentCompliant (f : Art244BranchEstablishmentFacts) : FactStatus :=
  FactStatus.all
    [f.appliedToChineseCompetentAuthorityWithCharterAndCert,
     f.approvedByCompetentAuthority,
     f.registeredWithCompanyRegistryAndLicensed]

@[legal_model] def art244Model : LegalModel (Art244BranchEstablishmentFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 244, "1"⟩,
     "外国公司在中华人民共和国境内设立分支机构，应当向中国主管机关提出申请，并提交其公司章程、所属国的公司登记证书等有关文件，经批准后，向公司登记机关依法办理登记，领取营业执照。"⟩
    "外国公司在境内设立分支机构实行前置审批加登记领照双阶段制，须向中国主管机关提交章程和所属国登记证书等文件获批后办理登记并领取营业执照。"
    "擅自设立衔接第261条责令改正/关闭及5万至20万元罚款。"
    art244EstablishmentCompliant
    (supporting :=
      [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 244, "2"⟩,
        "外国公司分支机构的审批办法由国务院另行规定。"⟩ "第244条第2款。"])
    (externalFacts := ["申请材料提交、中国主管机关批准及公司登记机关领照状态。"])

theorem art244_branch_establishment_iff (f : Art244BranchEstablishmentFacts) :
    (art244EstablishmentCompliant f = .established ↔
      f.appliedToChineseCompetentAuthorityWithCharterAndCert = .established ∧
      f.approvedByCompetentAuthority = .established ∧
      f.registeredWithCompanyRegistryAndLicensed = .established) ∧
    (art244EstablishmentCompliant f = .negated ↔
      f.appliedToChineseCompetentAuthorityWithCharterAndCert = .negated ∨
      f.approvedByCompetentAuthority = .negated ∨
      f.registeredWithCompanyRegistryAndLicensed = .negated) := by
  unfold art244EstablishmentCompliant
  constructor
  · simp only [FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
  · simp only [fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left]

/-- 第245条外国公司分支机构境内代表人与运营资金事实输入（金额单位：分）。 -/
@[legal_model] structure Art245BranchRepAndFundsFacts where
  designatedDomesticRepOrAgent : FactStatus
  allocatedCommensurateOperatingFunds : FactStatus
  stateCouncilMinimumFundsFen : Option Nat
  allocatedFundsFen : Nat
  deriving DecidableEq, Repr

/-- 第245条合规三态判定。 -/
@[legal_model] def art245Compliant (f : Art245BranchRepAndFundsFacts) : FactStatus :=
  let minCheck : FactStatus :=
    match f.stateCouncilMinimumFundsFen with
    | none => .established
    | some minFen => FactStatus.ofBool (decide (minFen ≤ f.allocatedFundsFen))
  FactStatus.all [f.designatedDomesticRepOrAgent, f.allocatedCommensurateOperatingFunds, minCheck]

@[legal_model] def art245Model : LegalModel (Art245BranchRepAndFundsFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 245, "1"⟩,
     "外国公司在中华人民共和国境内设立分支机构，应当在中华人民共和国境内指定负责该分支机构的代表人或者代理人，并向该分支机构拨付与其所从事的经营活动相适应的资金。"⟩
    "外国公司境内分支机构须在境内指定负责代表人或代理人并拨付相适应运营资金；国务院另行规定最低限额的还须满足该最低限额。"
    "`stateCouncilMinimumFundsFen = none` 表示该行业暂无国务院另行规定的最低资金限额。"
    art245Compliant
    (supporting :=
      [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 245, "2"⟩,
        "对外国公司分支机构的经营资金需要规定最低限额的，由国务院另行规定。"⟩ "第245条第2款。"])
    (externalFacts := ["境内代表人指定、拨付资金相适应性及国务院最低资金限额要求。"])

theorem art245_branch_rep_and_funds_iff (f : Art245BranchRepAndFundsFacts) :
    (art245Compliant f = .established ↔
      f.designatedDomesticRepOrAgent = .established ∧
      f.allocatedCommensurateOperatingFunds = .established ∧
      (∀ minFen, f.stateCouncilMinimumFundsFen = some minFen → minFen ≤ f.allocatedFundsFen)) ∧
    (art245Compliant f = .negated ↔
      f.designatedDomesticRepOrAgent = .negated ∨
      f.allocatedCommensurateOperatingFunds = .negated ∨
      (∃ minFen, f.stateCouncilMinimumFundsFen = some minFen ∧ f.allocatedFundsFen < minFen)) := by
  unfold art245Compliant
  cases hm : f.stateCouncilMinimumFundsFen with
  | none =>
    constructor
    · simp only [FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, and_true, reduceCtorEq, false_implies, implies_true]
    · simp only [fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_or_imp, exists_eq_left, reduceCtorEq, or_false, false_and, exists_false]
  | some minFen =>
    constructor
    · simp only [FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, (fs_ofBool_iff _).1, decide_eq_true_eq,
        Option.some.injEq, forall_eq']
    · simp only [fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_or_imp, exists_eq_left, (fs_ofBool_iff _).2, decide_eq_false_iff_not,
        Nat.not_le, Option.some.injEq, exists_eq_left']

/-- 第246条外国公司分支机构名称标明与章程置备事实输入。 -/
@[legal_model] structure Art246BranchNameCharterFacts where
  nameIndicatesNationalityAndLiabilityForm : FactStatus
  foreignCharterKeptAtBranch : FactStatus
  deriving DecidableEq, Repr

/-- 第246条合规三态判定。 -/
@[legal_model] def art246Compliant (f : Art246BranchNameCharterFacts) : FactStatus :=
  f.nameIndicatesNationalityAndLiabilityForm.and f.foreignCharterKeptAtBranch

@[legal_model] def art246Model : LegalModel (Art246BranchNameCharterFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 246, "1"⟩,
     "外国公司的分支机构应当在其名称中标明该外国公司的国籍及责任形式。"⟩
    "外国公司分支机构须在名称中标明外国公司国籍及责任形式，并在本机构置备该外国公司章程。"
    "两项义务并列适用于全部获批设立的外国公司境内分支机构。"
    art246Compliant
    (supporting :=
      [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 246, "2"⟩,
        "外国公司的分支机构应当在本机构中置备该外国公司章程。"⟩ "第246条第2款。"])
    (externalFacts := ["分支机构名称标注要素及章程置备情况。"])

theorem art246_branch_name_charter_iff (f : Art246BranchNameCharterFacts) :
    (art246Compliant f = .established ↔
      f.nameIndicatesNationalityAndLiabilityForm = .established ∧
      f.foreignCharterKeptAtBranch = .established) ∧
    (art246Compliant f = .negated ↔
      f.nameIndicatesNationalityAndLiabilityForm = .negated ∨
      f.foreignCharterKeptAtBranch = .negated) := by
  unfold art246Compliant
  exact ⟨FactStatus.and_eq_established_iff _ _, fs_and_eq_negated_iff _ _⟩

/-- 第247条外国公司分支机构非法人地位与外国公司民事责任事实输入。 -/
@[legal_model] structure Art247BranchLiabilityFacts where
  isForeignCompanyPrcBranch : FactStatus
  aroseFromPrcBusinessActivity : FactStatus
  deriving DecidableEq, Repr

/-- 第247条法律地位与责任归属结果。 -/
@[legal_model] structure Art247Outcome where
  hasChineseLegalPersonStatus : FactStatus
  foreignCompanyBearsCivilLiability : FactStatus
  deriving DecidableEq, Repr

/-- 第247条三态评估。 -/
@[legal_model] def art247Evaluate (f : Art247BranchLiabilityFacts) : Art247Outcome :=
  { hasChineseLegalPersonStatus := f.isForeignCompanyPrcBranch.not
    foreignCompanyBearsCivilLiability := f.isForeignCompanyPrcBranch.and f.aroseFromPrcBusinessActivity }

@[legal_model] def art247Model : LegalModel (Art247BranchLiabilityFacts → Art247Outcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 247, "1"⟩,
     "外国公司在中华人民共和国境内设立的分支机构不具有中国法人资格。"⟩
    "外国公司在境内设立的分支机构不具有中国法人资格，外国公司对其分支机构在中国境内进行的经营活动承担民事责任。"
    "分支机构对外以自身拨付资金清偿不足的，由设立该分支机构的外国公司承担最终民事责任。"
    art247Evaluate
    (supporting :=
      [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 247, "2"⟩,
        "外国公司对其分支机构在中华人民共和国境内进行经营活动承担民事责任。"⟩ "第247条第2款。"])
    (externalFacts := ["是否外国公司境内分支机构及争议债务是否源于境内经营活动。"])

theorem art247_branch_liability_full_iff (f : Art247BranchLiabilityFacts) :
    ((art247Evaluate f).hasChineseLegalPersonStatus = .established ↔
      f.isForeignCompanyPrcBranch = .negated) ∧
    ((art247Evaluate f).hasChineseLegalPersonStatus = .negated ↔
      f.isForeignCompanyPrcBranch = .established) ∧
    ((art247Evaluate f).foreignCompanyBearsCivilLiability = .established ↔
      f.isForeignCompanyPrcBranch = .established ∧ f.aroseFromPrcBusinessActivity = .established) ∧
    ((art247Evaluate f).foreignCompanyBearsCivilLiability = .negated ↔
      f.isForeignCompanyPrcBranch = .negated ∨ f.aroseFromPrcBusinessActivity = .negated) := by
  unfold art247Evaluate
  exact ⟨(fs_not_iff _).1, (fs_not_iff _).2,
         FactStatus.and_eq_established_iff _ _, fs_and_eq_negated_iff _ _⟩

/-- 第248条外国公司分支机构守法与权益保护事实输入。 -/
@[legal_model] structure Art248BranchConductFacts where
  isApprovedBranch : FactStatus
  compliesWithChineseLaws : FactStatus
  harmsChinesePublicInterest : FactStatus
  deriving DecidableEq, Repr

/-- 第248条合法合规与受中国法律保护结果。 -/
@[legal_model] structure Art248Outcome where
  conductLawful : FactStatus
  protectedByChineseLaw : FactStatus
  deriving DecidableEq, Repr

/-- 第248条三态评估。 -/
@[legal_model] def art248Evaluate (f : Art248BranchConductFacts) : Art248Outcome :=
  { conductLawful :=
      fsImplies f.isApprovedBranch (f.compliesWithChineseLaws.and f.harmsChinesePublicInterest.not)
    protectedByChineseLaw := f.isApprovedBranch }

@[legal_model] def art248Model : LegalModel (Art248BranchConductFacts → Art248Outcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 248, "1"⟩,
     "经批准设立的外国公司分支机构，在中华人民共和国境内从事业务活动，应当遵守中国的法律，不得损害中国的社会公共利益，其合法权益受中国法律保护。"⟩
    "经批准设立的外国公司分支机构须遵守中国法律且不得损害中国社会公共利益，其合法权益受中国法律保护。"
    "未经批准擅自设立的不享有本条“经批准设立”保护前提，且依第261条受处罚。"
    art248Evaluate
    (externalFacts := ["分支机构是否经批准设立、是否遵守中国法律及是否损害中国社会公共利益。"])

theorem art248_branch_conduct_full_iff (f : Art248BranchConductFacts) :
    ((art248Evaluate f).conductLawful = .established ↔
      f.isApprovedBranch = .negated ∨
      (f.compliesWithChineseLaws = .established ∧ f.harmsChinesePublicInterest = .negated)) ∧
    ((art248Evaluate f).conductLawful = .negated ↔
      f.isApprovedBranch = .established ∧
      (f.compliesWithChineseLaws = .negated ∨ f.harmsChinesePublicInterest = .established)) ∧
    (art248Evaluate f).protectedByChineseLaw = f.isApprovedBranch := by
  unfold art248Evaluate
  refine ⟨?_, ?_, rfl⟩
  · rw [(fsImplies_iff _ _).1, FactStatus.and_eq_established_iff, (fs_not_iff _).1]
  · rw [(fsImplies_iff _ _).2, fs_and_eq_negated_iff, (fs_not_iff _).2]

/-- 第249条外国公司撤销境内分支机构清算与财产出境禁止事实输入。 -/
@[legal_model] structure Art249BranchWithdrawalFacts where
  isWithdrawingPrcBranch : FactStatus
  debtsLawfullySettled : FactStatus
  liquidatedPerCompanyLawProcedure : FactStatus
  transferredBranchAssetsOutOfPrc : FactStatus
  deriving DecidableEq, Repr

/-- 第249条撤离清算与跨境资产转移双轨结果。 -/
@[legal_model] structure Art249Outcome where
  withdrawalLiquidationCompliant : FactStatus
  assetTransferLawful : FactStatus
  deriving DecidableEq, Repr

/-- 第249条撤离清算与资产转移合规三态判定。 -/
@[legal_model] def art249Evaluate (f : Art249BranchWithdrawalFacts) : Art249Outcome :=
  { withdrawalLiquidationCompliant :=
      fsImplies f.isWithdrawingPrcBranch
        (f.debtsLawfullySettled.and f.liquidatedPerCompanyLawProcedure)
    assetTransferLawful :=
      fsImplies (f.isWithdrawingPrcBranch.and f.transferredBranchAssetsOutOfPrc)
        f.debtsLawfullySettled }

@[legal_model] def art249Model : LegalModel (Art249BranchWithdrawalFacts → Art249Outcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 249, "1"⟩,
     "外国公司撤销其在中华人民共和国境内的分支机构时，应当依法清偿债务，依照本法有关公司清算程序的规定进行清算。未清偿债务之前，不得将其分支机构的财产转移至中华人民共和国境外。"⟩
    "外国公司撤销境内分支机构须依法清偿债务并依本法公司清算程序进行清算，且未清偿债务前严禁将分支机构财产转移至中国境外。"
    "两项义务独立输出：既核验清算与清偿总体合规，又单独核验跨境财产转移禁令。"
    art249Evaluate
    (externalFacts := ["撤销分支机构事实、债务清偿与清算程序履行情况及跨境财产转移状态。"])

theorem art249_branch_withdrawal_iff (f : Art249BranchWithdrawalFacts) :
    ((art249Evaluate f).withdrawalLiquidationCompliant = .established ↔
      f.isWithdrawingPrcBranch = .negated ∨
      (f.debtsLawfullySettled = .established ∧ f.liquidatedPerCompanyLawProcedure = .established)) ∧
    ((art249Evaluate f).withdrawalLiquidationCompliant = .negated ↔
      f.isWithdrawingPrcBranch = .established ∧
      (f.debtsLawfullySettled = .negated ∨ f.liquidatedPerCompanyLawProcedure = .negated)) ∧
    ((art249Evaluate f).assetTransferLawful = .established ↔
      (f.isWithdrawingPrcBranch = .negated ∨ f.transferredBranchAssetsOutOfPrc = .negated) ∨
      f.debtsLawfullySettled = .established) ∧
    ((art249Evaluate f).assetTransferLawful = .negated ↔
      f.isWithdrawingPrcBranch = .established ∧
      f.transferredBranchAssetsOutOfPrc = .established ∧
      f.debtsLawfullySettled = .negated) := by
  unfold art249Evaluate
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(fsImplies_iff _ _).1, FactStatus.and_eq_established_iff]
  · rw [(fsImplies_iff _ _).2, fs_and_eq_negated_iff]
  · rw [(fsImplies_iff _ _).1, fs_and_eq_negated_iff]
  · rw [(fsImplies_iff _ _).2, FactStatus.and_eq_established_iff, and_assoc]

end CnLaw.Semantics.CivilCommercial.CompanyLawPart2.DissolutionLiquidationAndForeignBranches
