import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Kernel.Interpretation
import CnLaw.Semantics.Economic.AssetAppraisalAndAudit.AppraisalGeneral

/-!
# 《中华人民共和国资产评估法》法律责任阶梯、缺陷边界反例证明与施行日
2016-07-02 通过，2016-12-01 施行。全国目录编号 `cn_05_047`；
条文逐字核对自固定官方镜像 `法律/资产评估法`（`lexifina/china-law@8cfb75cfc5`）。

## 模块范围与关键形式化结论
本模块完整形式化第七章法律责任与第八章附则（**第 44–55 条**），并遵循 `AGENTS.md` 反隐藏冲突铁律，
对法条中的关键边界重合、零违法所得罚款真空、主体口径收窄、公历年期限分歧及机构改革旧称给出纯内核证明：
- **第 44 条（评估专业人员一般违法六项）**：停业期间采用公历月/年区间（一般情形可以责令停止从业 6–12 个月；情节严重责令停止从业 12–60 个月）。证出**共享端点性质**（对应线索 `56149a783864`）：依“以上/以下含本数”，12 个月（1 年）同时落入两档边界，但一般档为裁量（“可以”）、严重档为必处（“责令”）且上限扩至 5 年，不存在倒挂，属常见阶梯衔接设计（留白而非逻辑死锁）；
- **第 45 条（评估专业人员签署虚假报告）**：一般档 24–60 个月（2–5 年），情节严重 60–120 个月（5–10 年），构成犯罪终身不得从事评估业务。证出**5 年共享端点**（线索 `796e6523041f`）及**终身禁业对第 11 条五年满期规则的严格压倒**；
- **第 46–48 条（无照经营、评估机构一般违法九项与第 2 款未备案/不符第 15 条、出具虚假报告）**：
  - 证出**零违法所得罚款真空定理**：第 46、47 条第 1 款、第 48 条均仅规定“有违法所得的，没收违法所得，并处违法所得一倍以上五倍以下罚款”，均未设置无违法所得情形的定额兜底罚款，致使 `illegalGainsFen = 0` 时依法无罚款区间（对比第 47 条第 2 款拒不改正可并处 1 万–5 万元罚款）；
  - 对第 46、47、48 条沿用「工商行政管理部门」旧称（线索 `8ef6efc610f8`、`807859c6ea9c`、`d7ad3857f133`）以 `Interpretation.Candidate` 区分 2016 字面文本与 2018 机构改革后市场监督管理部门承接；
  - 证出第 47 条第 1 款停业区间 `[1, 6]` 个月与第 48 条 `[6, 12]` 个月在 6 个月处端点相接；
- **第 49 条（一年内累计三次非停业处罚）**：采用 `CnLaw.Kernel.TimePeriod` 精确公历一年窗口，证出跨闰年 366 日与固定 365 日的分歧，并证出已受责令停业/停止从业处罚不计入该“三次”累计基数；
- **第 50 条（机构对外替代赔偿与故意/重大过失追偿权）**：证出一般过失不触发机构内部追偿权；
- **第 51–52 条（法定评估未委托及委托人五类违法与非法定评估委托人民事责任）**：精确“分”制 `10_000_000..50_000_000`（10 万–50 万元）罚款区间，并证出**第 27 条第 3 款与第 52 条第 1 款第 3 项主体口径收窄分歧**：第 27 条第 3 款禁止委托人串通唆使“评估机构或者评估专业人员”，而第 52 条第 1 款第 3 项字面仅列“评估机构或者评估师”，对法定评估中串通非评估师从业人员的情形留下待法学复核的规范衔接缝隙；
- **第 53–55 条**：行业协会违法处置、行政部门与协会工作人员失职责任及 2016-12-01 施行日判断。
-/

namespace CnLaw.Semantics.Economic.AssetAppraisalAndAudit.AppraisalLiability

open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.Interpretation
open CnLaw.Semantics.Economic.AssetAppraisalAndAudit.AppraisalGeneral

@[legal_auxiliary "三值析取成立的等价刻画"]
private theorem or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定成立的等价刻画"]
private theorem not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "以公历月数计算自起算日起的届满公历日（不含起算日、不作节假日顺延）"]
def suspensionEndDate (startDay : Ymd) (months : Nat) : TimeOutcome Ymd :=
  computePeriodEnd startDay (.months months) .excludeStartDay .noRollover (fun _ => .workday)

@[legal_auxiliary "违法所得一倍以上五倍以下罚款区间（精确至分）；无违法所得（0分）时依法无本项罚款区间"]
def gainsMultipleFineRange (illegalGainsFen : Nat) : Option (Nat × Nat) :=
  if 0 < illegalGainsFen then some (illegalGainsFen, 5 * illegalGainsFen) else none

/-! ## 第 44 条：评估专业人员六项一般违法的阶梯罚则与 1 年共享端点 -/

/-- 第 44 条明列的六项评估专业人员违法情形。 -/
@[legal_model, legal_non_action] inductive ProfessionalViolation where
  | privateEntrustmentAndFee
  | concurrentMultiInstitution
  | unfairSolicitation
  | nameLendingOrImpersonation
  | unhandledOrMajorOmissionSignature
  | illicitCompensationOrBenefit
  deriving DecidableEq, Repr

@[legal_model] def professionalViolations : LegalModel (List ProfessionalViolation) :=
  ⟨{ source := ⟨⟨.registered "cn_05_047", "2016-12-01", 44, "1"⟩,
        "评估专业人员违反本法规定，有下列情形之一的，由有关评估行政管理部门予以警告，可以责令停止从业六个月以上一年以下；有违法所得的，没收违法所得；情节严重的，责令停止从业一年以上五年以下；构成犯罪的，依法追究刑事责任："⟩
     methods := [.literal]
     supporting := [
       ⟨⟨⟨.registered "cn_05_047", "2016-12-01", 44, "1.1"⟩,
         "（一）私自接受委托从事业务、收取费用的；"⟩, .relatedProvision, "第 44 条第 1 项。"⟩,
       ⟨⟨⟨.registered "cn_05_047", "2016-12-01", 44, "1.2"⟩,
         "（二）同时在两个以上评估机构从事业务的；"⟩, .relatedProvision, "第 44 条第 2 项。"⟩,
       ⟨⟨⟨.registered "cn_05_047", "2016-12-01", 44, "1.3"⟩,
         "（三）采用欺骗、利诱、胁迫，或者贬损、诋毁其他评估专业人员等不正当手段招揽业务的；"⟩, .relatedProvision, "第 44 条第 3 项。"⟩,
       ⟨⟨⟨.registered "cn_05_047", "2016-12-01", 44, "1.4"⟩,
         "（四）允许他人以本人名义从事业务，或者冒用他人名义从事业务的；"⟩, .relatedProvision, "第 44 条第 4 项。"⟩,
       ⟨⟨⟨.registered "cn_05_047", "2016-12-01", 44, "1.5"⟩,
         "（五）签署本人未承办业务的评估报告或者有重大遗漏的评估报告的；"⟩, .relatedProvision, "第 44 条第 5 项。"⟩,
       ⟨⟨⟨.registered "cn_05_047", "2016-12-01", 44, "1.6"⟩,
         "（六）索要、收受或者变相索要、收受合同约定以外的酬金、财物，或者谋取其他不正当利益的。"⟩, .relatedProvision, "第 44 条第 6 项。"⟩]
     conclusion := "第 44 条列举六项评估专业人员一般违法情形（不含签署虚假评估报告，后者单列第 45 条）。"
     scopeNote := "仅列本条六项行政责任触发事由；第 14 条第 8 项兜底违法不自动落入本条。" },
   [.privateEntrustmentAndFee, .concurrentMultiInstitution, .unfairSolicitation,
    .nameLendingOrImpersonation, .unhandledOrMajorOmissionSignature,
    .illicitCompensationOrBenefit]⟩

@[legal_model] def professionalViolationTerms :
    LegalModel.EnumerationMapping professionalViolations :=
  { entries := [
      ("私自接受委托从事业务", [.privateEntrustmentAndFee]),
      ("同时在两个以上评估机构从事业务", [.concurrentMultiInstitution]),
      ("不正当手段招揽业务", [.unfairSolicitation]),
      ("允许他人以本人名义从事业务", [.nameLendingOrImpersonation]),
      ("签署本人未承办业务的评估报告", [.unhandledOrMajorOmissionSignature]),
      ("合同约定以外的酬金", [.illicitCompensationOrBenefit])
    ] }

/-- 第 44 条行政责任结构化输出。停业期限以精确公历月数 `[minMonths, maxMonths]` 表示，
并显式区分“可以责令停业”（裁量）与“责令停业”（必处）。 -/
@[legal_model] structure Art44Sanction where
  warningMandatory : Bool
  suspensionMandatory : Bool
  suspensionMonthsRange : Option (Nat × Nat)
  confiscateGainsFen : Nat
  criminalReferral : Bool
  deriving DecidableEq, Repr

@[legal_model] def art44Sanction :
    LegalModel (ProfessionalViolation → Bool → Nat → Bool → Art44Sanction) :=
  ⟨{ source := professionalViolations.reading.source
     methods := [.literal]
     supporting := professionalViolations.reading.supporting
     conclusion := "一般情节予以警告并可裁量责令停止从业 6 至 12 个公历月；有违法所得的没收；情节严重时强制责令停止从业 12 至 60 个公历月；构成犯罪依法追究刑事责任。"
     scopeNote := "以精确公历月表达 6 个月、1 年（12 个月）与 5 年（60 个月），实际到期日须用 TimePeriod 推算。一般档与严重档在 12 个月共享闭区间端点。"
     externalFacts := ["是否成立第 44 条六项情形之一、情节是否严重、违法所得金额（分）、是否构成犯罪。"] },
   fun _ serious gainsFen crime =>
     if serious then
       { warningMandatory := true
         suspensionMandatory := true
         suspensionMonthsRange := some (12, 60)
         confiscateGainsFen := gainsFen
         criminalReferral := crime }
     else
       { warningMandatory := true
         suspensionMandatory := false
         suspensionMonthsRange := some (6, 12)
         confiscateGainsFen := gainsFen
         criminalReferral := crime }⟩

/-- 线索 `56149a783864` 形式化核验：
1. 恰好 1 年（12 个公历月）同时位于一般情节 `[6, 12]` 与情节严重 `[12, 60]` 的交集；
2. 严重档将停止从业由裁量（`false`）升级为必处（`true`），上限由 12 个月严格扩至 60 个月，不存在罚则倒挂；
3. 同一 12 个月停业在跨闰年起算日 `2024-01-01` 对应精确公历日 `2025-01-01`（366 日）。 -/
theorem art44_shared_one_year_boundary_no_inversion (v : ProfessionalViolation) (g : Nat) :
    let ord := art44Sanction.expected v false g false
    let sev := art44Sanction.expected v true g false
    ord.suspensionMonthsRange = some (6, 12) ∧
    sev.suspensionMonthsRange = some (12, 60) ∧
    (6 ≤ 12 ∧ 12 ≤ 12) ∧ (12 ≤ 12 ∧ 12 ≤ 60) ∧
    ord.suspensionMandatory = false ∧
    sev.suspensionMandatory = true ∧
    suspensionEndDate { year := 2024, month := 1, day := 1 } 12 =
      .determined { year := 2025, month := 1, day := 1 } := by
  refine ⟨rfl, rfl, by omega, by omega, rfl, rfl, by decide⟩

/-! ## 第 45 条：评估专业人员签署虚假报告、5 年共享端点与犯罪终身禁业 -/

@[legal_model] structure Art45Sanction where
  suspensionMonthsRange : Nat × Nat
  confiscateGainsFen : Nat
  criminalReferral : Bool
  lifetimePracticeBan : Bool
  deriving DecidableEq, Repr

@[legal_model] def art45FalseReportSanction :
    LegalModel (Bool → Nat → Bool → Art45Sanction) :=
  ⟨{ source := ⟨⟨.registered "cn_05_047", "2016-12-01", 45, "1"⟩,
        "评估专业人员违反本法规定，签署虚假评估报告的，由有关评估行政管理部门责令停止从业两年以上五年以下；有违法所得的，没收违法所得；情节严重的，责令停止从业五年以上十年以下；构成犯罪的，依法追究刑事责任，终身不得从事评估业务。"⟩
     methods := [.literal]
     conclusion := "签署虚假评估报告一律必处停止从业：一般情节 24 至 60 个公历月，情节严重 60 至 120 个公历月；有违法所得的没收；构成犯罪的除刑事责任外，永久终身不得从事评估业务。"
     scopeNote := "第 45 条两档在 5 年（60 个月）处共享闭区间端点；构成犯罪触发的终身禁业不受第 11 条满五年解除之限。"
     externalFacts := ["评估专业人员签署虚假评估报告、情节是否严重、违法所得金额（分）、是否构成犯罪。"] },
   fun serious gainsFen crime =>
     { suspensionMonthsRange := if serious then (60, 120) else (24, 60)
       confiscateGainsFen := gainsFen
       criminalReferral := crime
       lifetimePracticeBan := crime }⟩

/-- 线索 `796e6523041f` 与第 45 条全称边界证明：
1. 恰好 5 年（60 个公历月）同时位于一般档 `[24, 60]` 与严重档 `[60, 120]` 的交集（共享边界而非完全重叠），严重档上限严格高于一般档；
2. 对任意情节、违法所得与犯罪事实，全称锁定停止从业区间、违法所得没收、刑事移送与本条终身禁业四项输出，证明本条终身禁业与刑事移送均恰在构罪时触发（未构罪者不触发本条终身禁业；本条不判断其他独立禁业事由）。 -/
theorem art45_shared_five_year_boundary (g : Nat) :
    let ord := art45FalseReportSanction.expected false g false
    let sev := art45FalseReportSanction.expected true g false
    ord.suspensionMonthsRange = (24, 60) ∧
    sev.suspensionMonthsRange = (60, 120) ∧
    (24 ≤ 60 ∧ 60 ≤ 60) ∧ (60 ≤ 60 ∧ 60 ≤ 120) ∧
    ord.suspensionMonthsRange.2 < sev.suspensionMonthsRange.2 ∧
    (∀ (s : Bool) (gains : Nat) (crime : Bool),
      (art45FalseReportSanction.expected s gains crime).suspensionMonthsRange =
        (if s then (60, 120) else (24, 60)) ∧
      (art45FalseReportSanction.expected s gains crime).confiscateGainsFen = gains ∧
      ((art45FalseReportSanction.expected s gains crime).criminalReferral = true ↔ crime = true) ∧
      ((art45FalseReportSanction.expected s gains crime).lifetimePracticeBan = true ↔ crime = true)) := by
  refine ⟨rfl, rfl, by omega, by omega, by simp [art45FalseReportSanction], ?_⟩
  intro s gains crime
  cases s <;> cases crime <;> simp [art45FalseReportSanction]

/-- 跨条文严格证明（第 11 条 vs 第 45 条）：
1. 对任意情节、违法所得与犯罪事实，第 45 条的终身禁业与刑事移送均充要等价于构罪，且一般/严重停止从业区间不因构罪与否而混淆（附一般情节零所得未构罪 vs 构罪正反对照）；
2. 即便刑罚执行完毕已满五年（第 11 条一般五年从业禁止已解除，返回 `.negated`），若该罪系因签署虚假评估报告构成犯罪，第 45 条的终身不得从事评估业务仍持续成立（此处仅判定第 45 条自身触发的终身禁业，不判断其他独立禁业事由）。 -/
theorem art45_lifetime_ban_overrides_art11_five_year_expiry (s : Bool) (g : Nat) :
    let startDay : Ymd := { year := 2020, month := 1, day := 1 }
    let afterFiveYears : Ymd := { year := 2025, month := 1, day := 1 }
    criminalPracticeBar.expected
      ⟨.established, .established, .negated, none, some startDay, afterFiveYears⟩ = .negated ∧
    (art45FalseReportSanction.expected s g true).lifetimePracticeBan = true ∧
    (art45FalseReportSanction.expected false 0 false =
      { suspensionMonthsRange := (24, 60)
        confiscateGainsFen := 0
        criminalReferral := false
        lifetimePracticeBan := false }) ∧
    (art45FalseReportSanction.expected false 0 true =
      { suspensionMonthsRange := (24, 60)
        confiscateGainsFen := 0
        criminalReferral := true
        lifetimePracticeBan := true }) ∧
    (∀ (sev : Bool) (gains : Nat) (crime : Bool),
      (art45FalseReportSanction.expected sev gains crime).lifetimePracticeBan = crime ∧
      (art45FalseReportSanction.expected sev gains crime).criminalReferral = crime ∧
      (art45FalseReportSanction.expected sev gains crime).suspensionMonthsRange =
        (if sev then (60, 120) else (24, 60))) := by
  refine ⟨by decide, by cases s <;> rfl, rfl, rfl, ?_⟩
  intro sev gains crime
  cases sev <;> cases crime <;> simp [art45FalseReportSanction]

/-! ## 第 46 条：未经登记以评估机构名义执业、零违法所得罚款真空与旧称承接 -/

@[legal_model] structure Art46Sanction where
  orderCeaseIllegalActivity : Bool
  confiscateGainsFen : Nat
  fineRangeFen : Option (Nat × Nat)
  deriving DecidableEq, Repr

@[legal_model] def art46UnregisteredSanction : LegalModel (Nat → Art46Sanction) :=
  ⟨{ source := ⟨⟨.registered "cn_05_047", "2016-12-01", 46, "1"⟩,
        "违反本法规定，未经工商登记以评估机构名义从事评估业务的，由工商行政管理部门责令停止违法活动；有违法所得的，没收违法所得，并处违法所得一倍以上五倍以下罚款。"⟩
     methods := [.literal]
     conclusion := "未经登记以评估机构名义执业的，责令停止违法活动；仅在存在违法所得（> 0 分）时没收并处一倍至五倍罚款，条文本身对无违法所得情形未设定定额罚款。"
     scopeNote := "条文沿用 2016 年旧称“工商行政管理部门”（线索 8ef6efc610f8），2018 年机构改革后市场监管部门的对应执法衔接另由多解释模型刻画。"
     externalFacts := ["未经市场主体登记以评估机构名义从事评估业务、违法所得精确金额（分）。"] },
   fun gainsFen =>
     { orderCeaseIllegalActivity := true
       confiscateGainsFen := gainsFen
       fineRangeFen := gainsMultipleFineRange gainsFen }⟩

/-- 第 46 条零违法所得罚款真空与全称金额定理：无违法所得（0 分）时依法无罚款区间，任意正数违法所得 `g > 0` 精确对应 `[g, 5*g]` 分罚款。 -/
theorem art46_zero_gains_no_statutory_fine :
    (art46UnregisteredSanction.expected 0).fineRangeFen = none ∧
    (art46UnregisteredSanction.expected 1).fineRangeFen = some (1, 5) ∧
    (art46UnregisteredSanction.expected 1000000).fineRangeFen = some (1000000, 5000000) ∧
    (∀ g : Nat,
      (art46UnregisteredSanction.expected g).orderCeaseIllegalActivity = true ∧
      (art46UnregisteredSanction.expected g).confiscateGainsFen = g ∧
      (art46UnregisteredSanction.expected g).fineRangeFen =
        if g = 0 then none else some (g, 5 * g)) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro g
  cases g with
  | zero => simp [art46UnregisteredSanction, gainsMultipleFineRange]
  | succ n => simp [art46UnregisteredSanction, gainsMultipleFineRange]

/-! ## 第 47 条：评估机构九项一般违法（第 1 款）与未备案/不符第 15 条（第 2 款） -/

/-- 第 47 条第 1 款明列的九项评估机构违法情形。 -/
@[legal_model, legal_non_action] inductive InstitutionViolation where
  | abuseBusinessForIllicitGain
  | nameLendingOrImpersonation
  | unfairSolicitation
  | conflictOfInterestEngagement
  | dualConflictingClients
  | majorOmissionReport
  | archiveRetentionViolation
  | unqualifiedPersonnelAssigned
  | negligentStaffSupervision
  deriving DecidableEq, Repr

@[legal_model] def institutionViolations : LegalModel (List InstitutionViolation) :=
  ⟨{ source := ⟨⟨.registered "cn_05_047", "2016-12-01", 47, "1"⟩,
        "评估机构违反本法规定，有下列情形之一的，由有关评估行政管理部门予以警告，可以责令停业一个月以上六个月以下；有违法所得的，没收违法所得，并处违法所得一倍以上五倍以下罚款；情节严重的，由工商行政管理部门吊销营业执照；构成犯罪的，依法追究刑事责任："⟩
     methods := [.literal]
     supporting := [
       ⟨⟨⟨.registered "cn_05_047", "2016-12-01", 47, "1.1"⟩,
         "（一）利用开展业务之便，谋取不正当利益的；"⟩, .relatedProvision, "第 47 条第 1 款第 1 项。"⟩,
       ⟨⟨⟨.registered "cn_05_047", "2016-12-01", 47, "1.2"⟩,
         "（二）允许其他机构以本机构名义开展业务，或者冒用其他机构名义开展业务的；"⟩, .relatedProvision, "第 47 条第 1 款第 2 项。"⟩,
       ⟨⟨⟨.registered "cn_05_047", "2016-12-01", 47, "1.3"⟩,
         "（三）以恶性压价、支付回扣、虚假宣传，或者贬损、诋毁其他评估机构等不正当手段招揽业务的；"⟩, .relatedProvision, "第 47 条第 1 款第 3 项。"⟩,
       ⟨⟨⟨.registered "cn_05_047", "2016-12-01", 47, "1.4"⟩,
         "（四）受理与自身有利害关系的业务的；"⟩, .relatedProvision, "第 47 条第 1 款第 4 项。"⟩,
       ⟨⟨⟨.registered "cn_05_047", "2016-12-01", 47, "1.5"⟩,
         "（五）分别接受利益冲突双方的委托，对同一评估对象进行评估的；"⟩, .relatedProvision, "第 47 条第 1 款第 5 项。"⟩,
       ⟨⟨⟨.registered "cn_05_047", "2016-12-01", 47, "1.6"⟩,
         "（六）出具有重大遗漏的评估报告的；"⟩, .relatedProvision, "第 47 条第 1 款第 6 项。"⟩,
       ⟨⟨⟨.registered "cn_05_047", "2016-12-01", 47, "1.7"⟩,
         "（七）未按本法规定的期限保存评估档案的；"⟩, .relatedProvision, "第 47 条第 1 款第 7 项。"⟩,
       ⟨⟨⟨.registered "cn_05_047", "2016-12-01", 47, "1.8"⟩,
         "（八）聘用或者指定不符合本法规定的人员从事评估业务的；"⟩, .relatedProvision, "第 47 条第 1 款第 8 项。"⟩,
       ⟨⟨⟨.registered "cn_05_047", "2016-12-01", 47, "1.9"⟩,
         "（九）对本机构的评估专业人员疏于管理，造成不良后果的。"⟩, .relatedProvision, "第 47 条第 1 款第 9 项。"⟩]
     conclusion := "第 47 条第 1 款列明评估机构九类一般违法情形（不含出具虚假报告，后者单列第 48 条）。"
     scopeNote := "第 9 项另要求“造成不良后果”作为构成要件；情节严重吊销营业执照的机关旧称见多解释对照。" },
   [.abuseBusinessForIllicitGain, .nameLendingOrImpersonation, .unfairSolicitation,
    .conflictOfInterestEngagement, .dualConflictingClients, .majorOmissionReport,
    .archiveRetentionViolation, .unqualifiedPersonnelAssigned, .negligentStaffSupervision]⟩

@[legal_model] def institutionViolationTerms :
    LegalModel.EnumerationMapping institutionViolations :=
  { entries := [
      ("谋取不正当利益", [.abuseBusinessForIllicitGain]),
      ("允许其他机构以本机构名义开展业务", [.nameLendingOrImpersonation]),
      ("不正当手段招揽业务", [.unfairSolicitation]),
      ("受理与自身有利害关系的业务", [.conflictOfInterestEngagement]),
      ("分别接受利益冲突双方的委托", [.dualConflictingClients]),
      ("出具有重大遗漏的评估报告", [.majorOmissionReport]),
      ("未按本法规定的期限保存评估档案", [.archiveRetentionViolation]),
      ("聘用或者指定不符合本法规定的人员", [.unqualifiedPersonnelAssigned]),
      ("对本机构的评估专业人员疏于管理", [.negligentStaffSupervision])
    ] }

@[legal_model] structure InstitutionPenaltyOutcome where
  warningMandatory : Bool
  suspensionMandatory : Bool
  suspensionMonthsRange : Option (Nat × Nat)
  confiscateGainsFen : Nat
  fineRangeFen : Option (Nat × Nat)
  licenseRevocationTriggered : Bool
  criminalReferral : Bool
  deriving DecidableEq, Repr

@[legal_model] def art47Para1Sanction :
    LegalModel (InstitutionViolation → Bool → Nat → Bool → InstitutionPenaltyOutcome) :=
  ⟨{ source := institutionViolations.reading.source
     methods := [.literal]
     supporting := institutionViolations.reading.supporting
     conclusion := "予以警告、可裁量责令停业 1 至 6 个公历月；有违法所得的没收并处 1 至 5 倍罚款；情节严重的由登记机关吊销营业执照；构成犯罪追究刑事责任。"
     scopeNote := "无违法所得时依法无本款罚款区间；吊销营业执照主体旧称“工商行政管理部门”（线索 807859c6ea9c）。"
     externalFacts := ["九项违法事由之一、情节严重、违法所得（分）、构成犯罪。"] },
   fun _ serious gainsFen crime =>
     { warningMandatory := true
       suspensionMandatory := false
       suspensionMonthsRange := some (1, 6)
       confiscateGainsFen := gainsFen
       fineRangeFen := gainsMultipleFineRange gainsFen
       licenseRevocationTriggered := serious
       criminalReferral := crime }⟩

@[legal_model] structure Art47Para2Sanction where
  orderRectify : Bool
  orderSuspendBusiness : Bool
  discretionaryFineRangeFen : Option (Nat × Nat)
  deriving DecidableEq, Repr

@[legal_model] def art47Para2Sanction :
    LegalModel (Bool → Bool → Bool → Art47Para2Sanction) :=
  ⟨{ source := ⟨⟨.registered "cn_05_047", "2016-12-01", 47, "2"⟩,
        "评估机构未按本法规定备案或者不符合本法第十五条规定的条件的，由有关评估行政管理部门责令改正；拒不改正的，责令停业，可以并处一万元以上五万元以下罚款。"⟩
     methods := [.literal]
     conclusion := "未备案或不符合第 15 条设立条件，先由有关评估行政管理部门责令改正；仅在拒不改正时责令停业并可裁量并处 1 万元至 5 万元（1,000,000 至 5,000,000 分）罚款。"
     scopeNote := "本款设明确前置责令改正程序；按期改正的不得直接停业或罚款。"
     externalFacts := ["未按规定备案、不符合第 15 条条件、是否拒不改正。"] },
   fun unfiled failsArt15 refusesRectify =>
     if unfiled || failsArt15 then
       { orderRectify := true
         orderSuspendBusiness := refusesRectify
         discretionaryFineRangeFen := if refusesRectify then some (1000000, 5000000) else none }
     else
       { orderRectify := false
         orderSuspendBusiness := false
         discretionaryFineRangeFen := none }⟩

theorem art47_para2_requires_refusal_before_fine (u f : Bool) :
    (art47Para2Sanction.expected u f false).orderSuspendBusiness = false ∧
    (art47Para2Sanction.expected u f false).discretionaryFineRangeFen = none ∧
    (art47Para2Sanction.expected true f true).discretionaryFineRangeFen =
      some (1000000, 5000000) := by
  cases u <;> cases f <;> decide

/-! ## 第 48 条：评估机构出具虚假评估报告、零违法所得罚款落差与机构改革执法分工 -/

@[legal_model] def art48FalseReportSanction :
    LegalModel (Bool → Nat → Bool → InstitutionPenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_047", "2016-12-01", 48, "1"⟩,
        "评估机构违反本法规定，出具虚假评估报告的，由有关评估行政管理部门责令停业六个月以上一年以下；有违法所得的，没收违法所得，并处违法所得一倍以上五倍以下罚款；情节严重的，由工商行政管理部门吊销营业执照；构成犯罪的，依法追究刑事责任。"⟩
     methods := [.literal]
     conclusion := "出具虚假评估报告必处责令停业 6 至 12 个公历月；有违法所得的没收并处 1 至 5 倍罚款；情节严重吊销营业执照；构成犯罪追究刑事责任。"
     scopeNote := "条文未设无违法所得情形的定额兜底罚款；吊销营业执照主体旧称“工商行政管理部门”（线索 d7ad3857f133），需与评估行政管理部门分工衔接。"
     externalFacts := ["评估机构出具虚假评估报告、情节严重、违法所得（分）、构成犯罪。"] },
   fun serious gainsFen crime =>
     { warningMandatory := false
       suspensionMandatory := true
       suspensionMonthsRange := some (6, 12)
       confiscateGainsFen := gainsFen
       fineRangeFen := gainsMultipleFineRange gainsFen
       licenseRevocationTriggered := serious
       criminalReferral := crime }⟩

/-- 反隐藏冲突反例定理（第 47 条第 1 款 / 第 48 条 vs 第 47 条第 2 款）：
1. 第 48 条出具虚假评估报告在无违法所得（0 分）时法定罚款区间为空（`none`），而较轻程序违法的第 47 条第 2 款拒不改正可处 1 万至 5 万元罚款；
2. 第 47 条第 1 款裁量停业 `[1, 6]` 个月与第 48 条必处停业 `[6, 12]` 个月在 6 个月处端点相接，但第 48 条升级为必处停业且上限翻倍。 -/
theorem art48_zero_gain_fine_cliff_and_six_month_boundary (v : InstitutionViolation) (s c : Bool) :
    (art48FalseReportSanction.expected s 0 c).fineRangeFen = none ∧
    (art47Para1Sanction.expected v s 0 c).fineRangeFen = none ∧
    (art47Para2Sanction.expected true false true).discretionaryFineRangeFen =
      some (1000000, 5000000) ∧
    (art47Para1Sanction.expected v s 0 c).suspensionMonthsRange = some (1, 6) ∧
    (art48FalseReportSanction.expected s 0 c).suspensionMonthsRange = some (6, 12) ∧
    (art47Para1Sanction.expected v s 0 c).suspensionMandatory = false ∧
    (art48FalseReportSanction.expected s 0 c).suspensionMandatory = true := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- 第 46、47、48 条沿用「工商行政管理部门」执法与吊照旧称的多解释对照
（覆盖候选线索 `8ef6efc610f8`、`807859c6ea9c`、`d7ad3857f133`）。 -/
@[legal_model] structure EnforcementAuthorityFacts where
  enforcedByLegacyAIC : Bool
  enforcedByMarketRegulation : Bool

@[legal_model] def art46To48EnforcementAuthorityCandidates :
    LegalModel (Candidate EnforcementAuthorityFacts × Candidate EnforcementAuthorityFacts) :=
  ⟨{ source := art48FalseReportSanction.reading.source
     methods := [.literal, .systematic, .historical]
     supporting := [
       ⟨art46UnregisteredSanction.reading.source, .relatedProvision,
         "第 46 条无照经营查处同样沿用工商行政管理部门旧称。"⟩,
       ⟨institutionViolations.reading.source, .relatedProvision,
         "第 47 条第 1 款情节严重吊销营业执照同样沿用工商行政管理部门旧称。"⟩]
     conclusion := "2018 年机构改革将原工商行政管理部门职责整合至市场监督管理部门；成文法条文仍保留旧称形成字面与改革后承接读法分歧，具体个案的移送与吊照衔接在实务核查中标注为需进一步核证具体执法权限转移文件。"
     scopeNote := "尊重既有 726 条实务核查结论：既不隐藏旧称字面分歧，也不凭旧称直接断定现行执法完全真空。"
     externalFacts := ["执法时点、实施吊照或查处机关及具体职责承接文件。"] },
   ( { id := "arts46_48_literal_legacy_aic"
       provisionId := "cn_05_047#art46_48"
       methods := [.literal]
       basis := { kind := .statutoryText
                  sourceTitle := "中华人民共和国资产评估法（2016）第46、47、48条"
                  effectiveDate := some 20161201
                  endDate := some 20180317
                  scopeNote := "改革前条文字面指向工商行政管理部门。" }
       status := .supersededByAuthority
       applies := fun _ => True
       holds := fun f => f.enforcedByLegacyAIC = true },
     { id := "arts46_48_post_2018_market_regulation"
       provisionId := "cn_05_047#art46_48"
       methods := [.systematic, .historical]
       basis := { kind := .adminNormative
                  sourceTitle := "2018年全国人大常委会关于国务院机构改革涉及法律规定的行政机关职责调整问题的决定"
                  effectiveDate := some 20180427
                  scopeNote := "原则性职责承接由市场监督管理部门行使，具体个案配合机制仍待专门法学复核。" }
       status := .admissibleOpen
       applies := fun _ => True
       holds := fun f => f.enforcedByMarketRegulation = true } )⟩

theorem arts46_48_stale_agency_divergence :
    let pair := art46To48EnforcementAuthorityCandidates.expected
    DisagreeOn (fun _ => True) pair.1.holds pair.2.holds := by
  dsimp only [art46To48EnforcementAuthorityCandidates]
  exact ⟨⟨false, true⟩, trivial, Or.inr ⟨rfl, by decide⟩⟩

/-! ## 第 49 条：一年内累计三次非停业处罚触发停业/停止从业（精确公历一年窗口） -/

/-- 单次历史处罚记录：记录处罚公历日期以及是否属于“责令停业、责令停止从业以外的处罚”。 -/
@[legal_model] structure PriorPenaltyRecord where
  penaltyDate : Ymd
  violatedThisLaw : Bool
  isSuspensionPenalty : Bool
  deriving DecidableEq, Repr

/-- 第 49 条一年内累计三次核验输入：`windowStart` 为首次计入处罚日，`records` 为历史处罚记录。 -/
@[legal_model] def art49CumulativeSuspension :
    LegalModel (Ymd → List PriorPenaltyRecord → Option (Nat × Nat)) :=
  ⟨{ source := ⟨⟨.registered "cn_05_047", "2016-12-01", 49, "1"⟩,
        "评估机构、评估专业人员在一年内累计三次因违反本法规定受到责令停业、责令停止从业以外处罚的，有关评估行政管理部门可以责令其停业或者停止从业一年以上五年以下。"⟩
     methods := [.literal]
     conclusion := "仅统计在以首次计入处罚日起算的精确公历一年闭区间内、因违反本法且不属于责令停业/责令停止从业的处罚次数；累计达到 3 次及以上方可裁量责令停业或停止从业 12 至 60 个公历月。"
     scopeNote := "已受责令停业或责令停止从业的处罚明确排除在累计基数之外；非法公历日期返回 none。"
     assumptions := ["“一年内”采用 TimePeriod.computePeriodEnd 精确公历一年（.excludeStartDay, .noRollover），区间为 [windowStart, windowEnd]。"]
     externalFacts := ["历次处罚日期、是否因违反本法受罚、处罚种类是否属于责令停业/停止从业。"] },
   fun windowStart records =>
     if !windowStart.valid then none
     else
       match computePeriodEnd windowStart (.years 1) .excludeStartDay .noRollover
               (fun _ => .workday) with
       | .unknown _ => none
       | .determined windowEnd =>
         let qualifying := records.filter fun r =>
           r.penaltyDate.valid && r.violatedThisLaw && !r.isSuspensionPenalty &&
           windowStart.le r.penaltyDate && r.penaltyDate.le windowEnd
         if 3 ≤ qualifying.length then some (12, 60) else none⟩

/-- 第 49 条精确公历一年窗口、排除停业及全称充要定理：
1. 在起算日有效且精确算得公历一年届满日的前提下，对任意历史处罚列表 `records`，返回裁量停业/停止从业区间 `some (12, 60)`（表示“可以责令”，属可裁量区间而非自动停业）当且仅当闭区间 `[windowStart, windowEnd]` 内符合有效日期、违反本法且非停业类的记录不少于 3 条；无效起算日一律返回 `none`；
2. 保留跨闰年满一年当日（2025-02-01，第 366 日）进入裁量区间、次日（2025-02-02）越窗不计入及三次中含一次停业处罚被排除的正反见证。 -/
theorem art49_suspension_excluded_and_leap_year_window :
    let d1 : Ymd := { year := 2024, month := 2, day := 1 }
    let d2 : Ymd := { year := 2024, month := 8, day := 1 }
    let d3Leap : Ymd := { year := 2025, month := 2, day := 1 }
    let d3Out : Ymd := { year := 2025, month := 2, day := 2 }
    d3Leap.toOrdinal - d1.toOrdinal = 366 ∧
    -- 2 次警告 + 1 次停业处罚不满足“停业以外累计三次”
    art49CumulativeSuspension.expected d1
      [⟨d1, true, false⟩, ⟨d2, true, false⟩, ⟨d3Leap, true, true⟩] = none ∧
    -- 跨闰年满 1 公历年当日（第 366 日）的第 3 次非停业处罚仍落入一年窗口（可裁量区间）
    art49CumulativeSuspension.expected d1
      [⟨d1, true, false⟩, ⟨d2, true, false⟩, ⟨d3Leap, true, false⟩] = some (12, 60) ∧
    -- 届满次日（2025-02-02）越出一年闭区间，不足三次，返回 none
    art49CumulativeSuspension.expected d1
      [⟨d1, true, false⟩, ⟨d2, true, false⟩, ⟨d3Out, true, false⟩] = none ∧
    -- 全称充要判定：锁定任意有效起算日、届满日与历史记录列表
    (∀ (windowStart windowEnd : Ymd) (records : List PriorPenaltyRecord),
      windowStart.valid = true →
      computePeriodEnd windowStart (.years 1) .excludeStartDay .noRollover
        (fun _ => .workday) = .determined windowEnd →
      (art49CumulativeSuspension.expected windowStart records = some (12, 60) ↔
        3 ≤ (records.filter fun r =>
          r.penaltyDate.valid && r.violatedThisLaw && !r.isSuspensionPenalty &&
          windowStart.le r.penaltyDate && r.penaltyDate.le windowEnd).length)) ∧
    (∀ (windowStart : Ymd) (records : List PriorPenaltyRecord),
      windowStart.valid = false →
      art49CumulativeSuspension.expected windowStart records = none) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro windowStart windowEnd records hValid hEnd
    simp only [art49CumulativeSuspension, hValid, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hEnd]
    split <;> simp_all
  · intro windowStart records hInvalid
    simp [art49CumulativeSuspension, hInvalid]

/-! ## 第 50 条：评估机构对外替代赔偿与向故意/重大过失人员的追偿权 -/

@[legal_model] structure CivilLiabilityInput where
  professionalViolatedLaw : FactStatus
  causedLossToClientOrParty : FactStatus
  institutionPaidCompensation : FactStatus
  professionalIntentional : FactStatus
  professionalGrossNegligence : FactStatus

@[legal_model] structure CivilLiabilityResult where
  institutionLiableExternally : FactStatus
  institutionMaySeekRecourse : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art50CivilLiabilityAndRecourse :
    LegalModel (CivilLiabilityInput → CivilLiabilityResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_047", "2016-12-01", 50, "1"⟩,
        "评估专业人员违反本法规定，给委托人或者其他相关当事人造成损失的，由其所在的评估机构依法承担赔偿责任。评估机构履行赔偿责任后，可以向有故意或者重大过失行为的评估专业人员追偿。"⟩
     methods := [.literal]
     conclusion := "专业人员违法致损的，由所在评估机构对外担责；机构实际履行赔偿后，仅可向具有故意或重大过失的专业人员追偿，一般过失不触发内部追偿权。"
     scopeNote := "第 32 条第 2 款委托人违规使用报告的免责事由须另行前置排除。"
     externalFacts := ["专业人员违法事实、损失及因果关系、机构已履行赔偿、专业人员是否存在故意或重大过失。"] },
   fun inp =>
     let liable := inp.professionalViolatedLaw.and inp.causedLossToClientOrParty
     let recourse := allEstablished
       [liable, inp.institutionPaidCompensation,
        inp.professionalIntentional.or inp.professionalGrossNegligence]
     ⟨liable, recourse⟩⟩

theorem art50_ordinary_negligence_bars_recourse :
    let res := art50CivilLiabilityAndRecourse.expected
      ⟨.established, .established, .established, .negated, .negated⟩
    res.institutionLiableExternally = .established ∧
    res.institutionMaySeekRecourse = .negated := ⟨rfl, rfl⟩

theorem art50_recourse_iff (inp : CivilLiabilityInput) :
    (art50CivilLiabilityAndRecourse.expected inp).institutionMaySeekRecourse = .established ↔
      inp.professionalViolatedLaw = .established ∧
      inp.causedLossToClientOrParty = .established ∧
      inp.institutionPaidCompensation = .established ∧
      (inp.professionalIntentional = .established ∨
       inp.professionalGrossNegligence = .established) := by
  cases inp with
  | mk v l p i g =>
    simp [art50CivilLiabilityAndRecourse, allEstablished, FactStatus.and_eq_established_iff,
      or_eq_established_iff, and_assoc]

/-! ## 第 51–52 条：法定评估未委托、委托人五类违法及第 27(3) vs 52(1)(3) 主体口径分歧 -/

@[legal_model] structure ClientStatutorySanction where
  orderRectify : Bool
  fineRangeFen : Option (Nat × Nat)
  confiscateGainsFen : Nat
  disciplinarySanction : Bool
  civilCompensation : Bool
  criminalReferral : Bool
  deriving DecidableEq, Repr

@[legal_model] def art51NonEntrustmentSanction :
    LegalModel (Bool → Bool → Bool → Bool → ClientStatutorySanction) :=
  ⟨{ source := ⟨⟨.registered "cn_05_047", "2016-12-01", 51, "1"⟩,
        "违反本法规定，应当委托评估机构进行法定评估而未委托的，由有关部门责令改正；拒不改正的，处十万元以上五十万元以下罚款；情节严重的，对直接负责的主管人员和其他直接责任人员依法给予处分；造成损失的，依法承担赔偿责任；构成犯罪的，依法追究刑事责任。"⟩
     methods := [.literal]
     conclusion := "法定评估应委托而未委托的，先责令改正；拒不改正的处 10 万至 50 万元（10,000,000 至 50,000,000 分）罚款；情节严重给予责任人处分；致损赔偿；构罪追刑。"
     scopeNote := "仅适用于第 3 条第 2 款法定评估情形；按期改正不触发罚款。"
     externalFacts := ["应当法定评估而未委托、拒不改正、情节严重、造成损失、构成犯罪。"] },
   fun refusesRectify serious causedLoss crime =>
     { orderRectify := true
       fineRangeFen := if refusesRectify then some (10000000, 50000000) else none
       confiscateGainsFen := 0
       disciplinarySanction := serious
       civilCompensation := causedLoss
       criminalReferral := crime }⟩

theorem art51_fine_range_iff (r s l c : Bool) :
    (art51NonEntrustmentSanction.expected r s l c).fineRangeFen = some (10000000, 50000000) ↔
      r = true := by
  cases r <;> simp [art51NonEntrustmentSanction]

/-- 第 52 条第 1 款明列的法定评估委托人五类违法情形。 -/
@[legal_model, legal_non_action] inductive StatutoryClientViolation where
  | unlawfulSelection
  | kickbackSolicitationOrReceipt
  | colludeForFalseReportWithInstOrAppraiser
  | untruthfulMaterials
  | improperReportUse
  deriving DecidableEq, Repr

@[legal_model] def statutoryClientViolations : LegalModel (List StatutoryClientViolation) :=
  ⟨{ source := ⟨⟨.registered "cn_05_047", "2016-12-01", 52, "1"⟩,
        "违反本法规定，委托人在法定评估中有下列情形之一的，由有关评估行政管理部门会同有关部门责令改正；拒不改正的，处十万元以上五十万元以下罚款；有违法所得的，没收违法所得；情节严重的，对直接负责的主管人员和其他直接责任人员依法给予处分；造成损失的，依法承担赔偿责任；构成犯罪的，依法追究刑事责任："⟩
     methods := [.literal]
     supporting := [
       ⟨⟨⟨.registered "cn_05_047", "2016-12-01", 52, "1.1"⟩,
         "（一）未依法选择评估机构的；"⟩, .relatedProvision, "第 52 条第 1 款第 1 项。"⟩,
       ⟨⟨⟨.registered "cn_05_047", "2016-12-01", 52, "1.2"⟩,
         "（二）索要、收受或者变相索要、收受回扣的；"⟩, .relatedProvision, "第 52 条第 1 款第 2 项。"⟩,
       ⟨⟨⟨.registered "cn_05_047", "2016-12-01", 52, "1.3"⟩,
         "（三）串通、唆使评估机构或者评估师出具虚假评估报告的；"⟩, .relatedProvision, "第 52 条第 1 款第 3 项。"⟩,
       ⟨⟨⟨.registered "cn_05_047", "2016-12-01", 52, "1.4"⟩,
         "（四）不如实向评估机构提供权属证明、财务会计信息和其他资料的；"⟩, .relatedProvision, "第 52 条第 1 款第 4 项。"⟩,
       ⟨⟨⟨.registered "cn_05_047", "2016-12-01", 52, "1.5"⟩,
         "（五）未按照法律规定和评估报告载明的使用范围使用评估报告的。"⟩, .relatedProvision, "第 52 条第 1 款第 5 项。"⟩]
     conclusion := "第 52 条第 1 款对法定评估中的五类委托人违法行为设行政处罚，第 2 款对非法定评估委托人仅设致损民事赔偿责任。"
     scopeNote := "注意第 3 项字面写明“评估机构或者评估师”，较第 27 条第 3 款“评估机构或者评估专业人员”范围更窄。" },
   [.unlawfulSelection, .kickbackSolicitationOrReceipt,
    .colludeForFalseReportWithInstOrAppraiser, .untruthfulMaterials, .improperReportUse]⟩

@[legal_model] def statutoryClientViolationTerms :
    LegalModel.EnumerationMapping statutoryClientViolations :=
  { entries := [
      ("未依法选择评估机构", [.unlawfulSelection]),
      ("索要、收受或者变相索要、收受回扣", [.kickbackSolicitationOrReceipt]),
      ("串通、唆使评估机构或者评估师出具虚假评估报告",
        [.colludeForFalseReportWithInstOrAppraiser]),
      ("不如实向评估机构提供权属证明", [.untruthfulMaterials]),
      ("未按照法律规定和评估报告载明的使用范围使用评估报告", [.improperReportUse])
    ] }

@[legal_model] def art52ClientSanction :
    LegalModel (Bool → StatutoryClientViolation → Bool → Nat → Bool → Bool → Bool →
      ClientStatutorySanction) :=
  ⟨{ source := statutoryClientViolations.reading.source
     methods := [.literal, .systematic]
     supporting := statutoryClientViolations.reading.supporting ++ [
       ⟨⟨⟨.registered "cn_05_047", "2016-12-01", 52, "2"⟩,
         "前款规定以外的委托人违反本法规定，给他人造成损失的，依法承担赔偿责任。"⟩,
        .relatedProvision, "第 52 条第 2 款非法定评估委托人仅负民事赔偿责任。"⟩]
     conclusion := "法定评估委托人触犯五项之一且拒不改正的，处 10 万至 50 万元罚款并没收违法所得等；非法定评估委托人不适用第 1 款行政罚款，仅致损时承担民事赔偿责任。"
     scopeNote := "区分法定评估与非法定评估委托人的责任轨道。"
     externalFacts := ["是否属于法定评估、触犯五项之一、拒不改正、违法所得（分）、情节严重、造成损失、构成犯罪。"] },
   fun isStatutory _ refusesRectify gainsFen serious causedLoss crime =>
     if isStatutory then
       { orderRectify := true
         fineRangeFen := if refusesRectify then some (10000000, 50000000) else none
         confiscateGainsFen := gainsFen
         disciplinarySanction := serious
         civilCompensation := causedLoss
         criminalReferral := crime }
     else
       { orderRectify := false
         fineRangeFen := none
         confiscateGainsFen := 0
         disciplinarySanction := false
         civilCompensation := causedLoss
         criminalReferral := false }⟩

theorem art52_non_statutory_client_no_admin_fine (v : StatutoryClientViolation)
    (r s c : Bool) (g : Nat) :
    (art52ClientSanction.expected false v r g s true c).fineRangeFen = none ∧
    (art52ClientSanction.expected false v r g s true c).civilCompensation = true ∧
    (art52ClientSanction.expected true v true g s true c).fineRangeFen =
      some (10000000, 50000000) := by
  exact ⟨rfl, rfl, rfl⟩

/-- 反隐藏冲突：第 27 条第 3 款禁止委托人串通唆使“评估机构或者评估专业人员”出具虚假报告，
而第 52 条第 1 款第 3 项字面仅覆盖“评估机构或者评估师”。
以结构化事实记录被串通对象类别（评估机构 / 评估师 / 其他非评估师评估专业人员）。 -/
@[legal_model] structure CollusionTargetFacts where
  isStatutoryAppraisal : Bool
  targetIsInstitution : Bool
  targetIsAppraiser : Bool
  targetIsNonAppraiserProfessional : Bool

@[legal_model] def art27vs52CollusionGap :
    LegalModel (CollusionTargetFacts → Bool × Bool) :=
  ⟨{ source := ⟨⟨.registered "cn_05_047", "2016-12-01", 27, "3"⟩,
        "委托人不得串通、唆使评估机构或者评估专业人员出具虚假评估报告。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_05_047", "2016-12-01", 52, "1.3"⟩,
         "（三）串通、唆使评估机构或者评估师出具虚假评估报告的；"⟩,
        .relatedProvision, "第 52 条第 1 款第 3 项字面主体限于评估机构或者评估师。"⟩,
       ⟨⟨⟨.registered "cn_05_047", "2016-12-01", 8, "1"⟩,
         "评估专业人员包括评估师和其他具有评估专业知识及实践经验的评估从业人员。"⟩,
        .relatedProvision, "第 8 条第 1 款明定评估专业人员范围宽于评估师。"⟩]
     conclusion := "输出首项为是否违反第 27 条第 3 款行为禁令，次项为是否字面命中第 52 条第 1 款第 3 项法定评估行政罚则；在法定评估中委托人仅串通非评估师评估从业人员参与造假时，两项字面出现分歧。"
     scopeNote := "此文本口径收窄现象登记为待法学复核线索（可能系立法者呼应第 28 条法定评估由评估师承办签署所致，亦可能对参与现场调查的其他评估从业人员留有解释空白），不武断定性为立法瑕疵。"
     externalFacts := ["法定评估属性、委托人实际串通或唆使的对象身份。"] },
   fun f =>
     let breachesArt27 :=
       f.targetIsInstitution || f.targetIsAppraiser || f.targetIsNonAppraiserProfessional
     let literalArt52 :=
       f.isStatutoryAppraisal && (f.targetIsInstitution || f.targetIsAppraiser)
     (breachesArt27, literalArt52)⟩

/-- 第 8、27(3)、52(1)(3) 条完整判定与非评估师字面分歧证明：
1. 对任意 `f : CollusionTargetFacts`，全称独立锁定两项输出：首项（第 27 条第 3 款禁令）当且仅当串通对象涵盖机构、评估师或其他评估从业人员任一；次项（第 52 条第 1 款第 3 项字面罚则）当且仅当属法定评估且串通对象涵盖机构或评估师；
2. 给出具体正反对照（法定评估中仅串通非评估师为 `(true, false)`、仅串通评估师为 `(true, true)`、非法定评估中串通评估师为 `(true, false)`）并保留存在性分歧见证；此处仅刻画字面口径差异，不由此推定体系性免责或立法错误。 -/
theorem art52_narrowing_vs_art27_counterexample :
    (∃ f : CollusionTargetFacts,
      f.isStatutoryAppraisal = true ∧
      (art27vs52CollusionGap.expected f).1 = true ∧
      (art27vs52CollusionGap.expected f).2 = false) ∧
    art27vs52CollusionGap.expected ⟨true, false, false, true⟩ = (true, false) ∧
    art27vs52CollusionGap.expected ⟨true, false, true, false⟩ = (true, true) ∧
    art27vs52CollusionGap.expected ⟨false, false, true, false⟩ = (true, false) ∧
    (∀ f : CollusionTargetFacts,
      ((art27vs52CollusionGap.expected f).1 = true ↔
        f.targetIsInstitution = true ∨ f.targetIsAppraiser = true ∨
        f.targetIsNonAppraiserProfessional = true) ∧
      ((art27vs52CollusionGap.expected f).2 = true ↔
        f.isStatutoryAppraisal = true ∧
        (f.targetIsInstitution = true ∨ f.targetIsAppraiser = true))) := by
  refine ⟨⟨⟨true, false, false, true⟩, rfl, rfl, rfl⟩, rfl, rfl, rfl, ?_⟩
  intro f
  rcases f with ⟨isStat, isInst, isApp, isNonApp⟩
  cases isStat <;> cases isInst <;> cases isApp <;> cases isNonApp <;> decide

/-! ## 第 53–55 条：协会违法、公职人员失职责任与施行日 -/

@[legal_model] structure Art53Sanction where
  warningAndRectify : Bool
  notifyRegistrationOrganPermitted : Bool
  deriving DecidableEq, Repr

@[legal_model] def art53AssociationSanction : LegalModel (Bool → Bool → Art53Sanction) :=
  ⟨{ source := ⟨⟨.registered "cn_05_047", "2016-12-01", 53, "1"⟩,
        "评估行业协会违反本法规定的，由有关评估行政管理部门给予警告，责令改正；拒不改正的，可以通报登记管理机关，由其依法给予处罚。"⟩
     methods := [.literal]
     conclusion := "评估行业协会违反本法规定的，先给予警告并责令改正；拒不改正时，评估行政管理部门可通报登记管理机关依法处罚。"
     scopeNote := "评估行政管理部门对协会本身不直接处以罚款，仅在拒不改正时通报登记管理机关。"
     externalFacts := ["行业协会违反本法规定、是否拒不改正。"] },
   fun violated refusesRectify =>
     ⟨violated, violated && refusesRectify⟩⟩

theorem art53_escalation_iff (v r : Bool) :
    (art53AssociationSanction.expected v r).notifyRegistrationOrganPermitted = true ↔
      v = true ∧ r = true := by
  cases v <;> cases r <;> decide

@[legal_model] structure Art54LiabilityResult where
  disciplinarySanction : FactStatus
  criminalReferral : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art54StaffMisconduct :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      Art54LiabilityResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_047", "2016-12-01", 54, "1"⟩,
        "有关行政管理部门、评估行业协会工作人员违反本法规定，滥用职权、玩忽职守或者徇私舞弊的，依法给予处分；构成犯罪的，依法追究刑事责任。"⟩
     methods := [.literal]
     conclusion := "有关行政管理部门或评估行业协会工作人员违反本法并存在滥用职权、玩忽职守、徇私舞弊任一行为的，依法给予处分；构成犯罪的依法追究刑事责任。"
     scopeNote := "三类失职行为为析取关系；仅违反本法但未查明该三类情形之一时，不直接适用本条处分。"
     externalFacts := ["工作人员身份及违反本法事实、滥用职权/玩忽职守/徇私舞弊及构成犯罪事实。"] },
   fun subjectAndBreach abuse neglect favoritism crime =>
     let misconduct := gated subjectAndBreach (anyEstablished [abuse, neglect, favoritism])
     ⟨misconduct, misconduct.and crime⟩⟩

theorem art54_misconduct_iff (s a n f c : FactStatus) :
    (art54StaffMisconduct.expected s a n f c).disciplinarySanction = .established ↔
      s = .established ∧ (a = .established ∨ n = .established ∨ f = .established) := by
  cases s <;>
    simp [art54StaffMisconduct, gated, anyEstablished, or_eq_established_iff]

@[legal_model] def art55CommencementActive : LegalModel (Ymd → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_047", "2016-12-01", 55, "1"⟩,
        "本法自2016年12月1日起施行。"⟩
     methods := [.literal]
     conclusion := "有效公历日期早于 2016-12-01 时本法尚未施行，自 2016-12-01 起（含当日）进入施行期；非法公历日期返回未定。"
     scopeNote := "仅核对日历日期与第 55 条施行日界限，不判断未来尚未发生的废止或个案溯及力。"
     externalFacts := ["待核查的真实公历日期。"] },
   fun d =>
     if !d.valid then .undetermined
     else FactStatus.ofBool (({ year := 2016, month := 12, day := 1 } : Ymd).le d)⟩

theorem art55_commencement_boundary :
    art55CommencementActive.expected { year := 2016, month := 11, day := 30 } = .negated ∧
    art55CommencementActive.expected { year := 2016, month := 12, day := 1 } = .established ∧
    art55CommencementActive.expected { year := 2016, month := 2, day := 30 } = .undetermined := by
  decide

example :
    [professionalViolations.reading.source, art45FalseReportSanction.reading.source,
     art46UnregisteredSanction.reading.source, institutionViolations.reading.source,
     art47Para2Sanction.reading.source, art48FalseReportSanction.reading.source,
     art49CumulativeSuspension.reading.source, art50CivilLiabilityAndRecourse.reading.source,
     art51NonEntrustmentSanction.reading.source, statutoryClientViolations.reading.source,
     art53AssociationSanction.reading.source, art54StaffMisconduct.reading.source,
     art55CommencementActive.reading.source].map
      (fun s => (s.provision.article, s.provision.paragraph)) =
    [(44, "1"), (45, "1"), (46, "1"), (47, "1"), (47, "2"), (48, "1"),
     (49, "1"), (50, "1"), (51, "1"), (52, "1"), (53, "1"), (54, "1"), (55, "1")] := by
  decide

/-! ## 三态否定与完整刻画补充定理 -/

theorem art50_civil_liability_and_recourse_tristate_iff (inp : CivilLiabilityInput) :
    ((art50CivilLiabilityAndRecourse.expected inp).institutionLiableExternally = .established ↔
      inp.professionalViolatedLaw = .established ∧ inp.causedLossToClientOrParty = .established) ∧
    ((art50CivilLiabilityAndRecourse.expected inp).institutionLiableExternally = .negated ↔
      inp.professionalViolatedLaw = .negated ∨ inp.causedLossToClientOrParty = .negated) ∧
    ((art50CivilLiabilityAndRecourse.expected inp).institutionMaySeekRecourse = .negated ↔
      inp.professionalViolatedLaw = .negated ∨
      inp.causedLossToClientOrParty = .negated ∨
      inp.institutionPaidCompensation = .negated ∨
      (inp.professionalIntentional = .negated ∧ inp.professionalGrossNegligence = .negated)) := by
  simp [art50CivilLiabilityAndRecourse, allEstablished,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_negated_iff, or_assoc]

theorem art54_misconduct_tristate_iff (s a n f c : FactStatus) :
    (s ≠ .established →
      art54StaffMisconduct.expected s a n f c = ⟨.undetermined, if c = .negated then .negated else .undetermined⟩) ∧
    ((art54StaffMisconduct.expected s a n f c).disciplinarySanction = .negated ↔
      s = .established ∧ a = .negated ∧ n = .negated ∧ f = .negated) ∧
    ((art54StaffMisconduct.expected s a n f c).criminalReferral = .established ↔
      s = .established ∧ (a = .established ∨ n = .established ∨ f = .established) ∧
      c = .established) ∧
    ((art54StaffMisconduct.expected s a n f c).criminalReferral = .negated ↔
      (s = .established ∧ a = .negated ∧ n = .negated ∧ f = .negated) ∨ c = .negated) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hne
    cases s
    · exact absurd rfl hne
    · cases c <;> simp [art54StaffMisconduct, gated, FactStatus.and]
    · cases c <;> simp [art54StaffMisconduct, gated, FactStatus.and]
  · cases s <;> simp [art54StaffMisconduct, gated, anyEstablished, FactStatus.or_eq_negated_iff]
  · cases s <;>
      simp [art54StaffMisconduct, gated, anyEstablished, FactStatus.and_eq_established_iff,
        FactStatus.or_eq_established_iff]
  · cases s <;>
      simp [art54StaffMisconduct, gated, anyEstablished, FactStatus.and_eq_negated_iff,
        FactStatus.or_eq_negated_iff]

theorem art55_commencement_active_tristate_iff (d : Ymd) :
    (d.valid = false → art55CommencementActive.expected d = .undetermined) ∧
    (d.valid = true →
      (art55CommencementActive.expected d = .established ↔
        ({ year := 2016, month := 12, day := 1 } : Ymd).le d = true) ∧
      (art55CommencementActive.expected d = .negated ↔
        ({ year := 2016, month := 12, day := 1 } : Ymd).le d = false)) := by
  constructor
  · intro hinv
    simp [art55CommencementActive, hinv]
  · intro hv
    simp [art55CommencementActive, hv, FactStatus.ofBool_eq_established_iff,
      FactStatus.ofBool_eq_negated_iff]

end CnLaw.Semantics.Economic.AssetAppraisalAndAudit.AppraisalLiability
