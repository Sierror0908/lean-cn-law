import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.Interpretation
import CnLaw.Semantics.Economic.CentralBankAndBankingSupervision.PBOCGovernance
import CnLaw.Semantics.Economic.CentralBankAndBankingSupervision.PBOCCurrencyAndPolicy
import CnLaw.Semantics.Economic.CentralBankAndBankingSupervision.PBOCLiability
import CnLaw.Semantics.Economic.CentralBankAndBankingSupervision.BankingSupervisionOrg
import CnLaw.Semantics.Economic.CentralBankAndBankingSupervision.BankingSupervisionDuties

/-!
# 《中华人民共和国银行业监督管理法》第五章法律责任及两法跨法对照证明

- **正式法名**：《中华人民共和国银行业监督管理法》（`cn_05_035`）
- **文本版别**：2006 年 10 月 31 日修正，2007 年 1 月 1 日起施行
- **本模块覆盖条款**：第五章全部七条（第 43、44、45、46、47、48、49 条），
  外加《中国人民银行法》（`cn_05_023`）与《银行业监督管理法》（`cn_05_035`）跨法结构对照定理。
- **核心建模内容与反隐藏冲突证明**：
  1. 第 43 条监管工作人员七类履职违法（第 1 款）与贪污泄密（第 2 款，含“个人隐私”扩张）之
     **刑行衔接条件不对称证明**（第 1 款处分不以“尚不构成犯罪”为限，第 2 款限“尚不构成犯罪”）；
  2. 第 44 条擅自设立/非法经营（强制取缔 + 非犯罪没收与 50 万元分界罚款）与第 45 条四类持牌机构重大违法
     （责令改正 + 没收 + 50 万元分界罚款 + 停业整顿/吊销许可证）的精确整数分建模，证出：
     - **50 万元违法所得分界处 `+50 万元`（`+50,000,000` 分）上限断崖跃升**；
     - **第 44 条与第 45 条在“构成犯罪”时行政罚款触发条件的条文不对称**；
  3. 第 46 条六类违法（20 万–50 万立即罚款 + 情节特别严重/逾期停业吊销）与第 47 条未按规定报送报表
     （先责令改正、逾期未改才罚 10 万–30 万）的**两阶段宽限边界对比证明**；
  4. 第 48 条对直接责任人员三类处分措施，证出**第 2 项个人罚款受“机构行为尚不构成犯罪”硬约束、而第 1/3 项纪律处分与行业禁入不受此限**的不对称结构；
  5. 第 49 条阻碍检查调查的治安管理处罚与刑事责任分流；
  6. 跨法结构定理：两法 50 万元罚款断崖完全同构（央行法第 46 条 = 银监法第 44、45 条）、
     信息共享双向对称、境外管辖范围差、以及兼职禁令中“基金会”列举差异。
-/

namespace CnLaw.Semantics.Economic.CentralBankAndBankingSupervision.BankingSupervisionLiability

open CnLaw CnLaw.Organization
open CnLaw.Semantics.Economic.CentralBankAndBankingSupervision.PBOCGovernance
open CnLaw.Semantics.Economic.CentralBankAndBankingSupervision.PBOCCurrencyAndPolicy
open CnLaw.Semantics.Economic.CentralBankAndBankingSupervision.PBOCLiability
open CnLaw.Semantics.Economic.CentralBankAndBankingSupervision.BankingSupervisionOrg
open CnLaw.Semantics.Economic.CentralBankAndBankingSupervision.BankingSupervisionDuties

/-! ## 第五章 法律责任（第 43–49 条） -/

/-- 第 43 条第 1 款明列的监管工作人员七类履职违法情形。 -/
@[legal_model, legal_non_action] inductive Art43StaffDereliction where
  | unlawfulLicensingApproval
  | unlawfulOnsiteInspection
  | failureToReportEmergencyArt28
  | unlawfulAccountInquiryOrFreeze
  | unlawfulMeasureOrPenalty
  | unlawfulInvestigationArt42
  | otherAbuseOrDereliction
  deriving DecidableEq, Repr

@[legal_model] def art43StaffDerelictions : LegalModel (List Art43StaffDereliction) :=
  ⟨{ source := .inEdition ⟨"cn_05_035", "2007-01-01"⟩ (.ordinary 43) "1"
        "银行业监督管理机构从事监督管理工作的人员有下列情形之一的，依法给予行政处分；构成犯罪的，依法追究刑事责任：（一）违反规定审查批准银行业金融机构的设立、变更、终止，以及业务范围和业务范围内的业务品种的；（二）违反规定对银行业金融机构进行现场检查的；（三）未依照本法第二十八条规定报告突发事件的；（四）违反规定查询账户或者申请冻结资金的；（五）违反规定对银行业金融机构采取措施或者处罚的；（六）违反本法第四十二条规定对有关单位或者个人进行调查的；（七）滥用职权、玩忽职守的其他行为。"
     methods := [.literal]
     conclusion := "第 43 条第 1 款明列六项具体监管失职行为及一项兜底滥用职权、玩忽职守行为。"
     scopeNote := "其中第 6 项衔接 2006 年修正新增的第 42 条调查权，应按 2007-01-01 施行日核定适用时间。" },
   [.unlawfulLicensingApproval, .unlawfulOnsiteInspection, .failureToReportEmergencyArt28,
    .unlawfulAccountInquiryOrFreeze, .unlawfulMeasureOrPenalty, .unlawfulInvestigationArt42,
    .otherAbuseOrDereliction]⟩

@[legal_model] def art43StaffDerelictionsMapping :
    LegalModel.EnumerationMapping art43StaffDerelictions :=
  { entries := [
      ("审查批准银行业金融机构的设立", [.unlawfulLicensingApproval]),
      ("对银行业金融机构进行现场检查", [.unlawfulOnsiteInspection]),
      ("报告突发事件", [.failureToReportEmergencyArt28]),
      ("查询账户或者申请冻结资金", [.unlawfulAccountInquiryOrFreeze]),
      ("采取措施或者处罚", [.unlawfulMeasureOrPenalty]),
      ("对有关单位或者个人进行调查", [.unlawfulInvestigationArt42]),
      ("滥用职权、玩忽职守的其他行为", [.otherAbuseOrDereliction])
    ] }

/-- 第 43 条第 1 款与第 2 款：监管人员违法追责模型。
参数 `isPara2` 为 `false` 评估第 1 款七类行为，为 `true` 评估第 2 款贪污受贿或泄露国家秘密、商业秘密、个人隐私。
返回 `(是否给予行政处分, 是否追究刑事责任)`。 -/
@[legal_model] def art43StaffLiability :
    LegalModel (FactStatus → Bool → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_035", "2007-01-01"⟩ (.ordinary 43) "2"
        "银行业监督管理机构从事监督管理工作的人员贪污受贿，泄露国家秘密、商业秘密和个人隐私，构成犯罪的，依法追究刑事责任；尚不构成犯罪的，依法给予行政处分。"
     methods := [.literal, .systematic]
     supporting := [⟨art43StaffDerelictions.reading.source, .relatedProvision, "第 43 条第 1 款写“依法给予行政处分；构成犯罪的，依法追究刑事责任”。"⟩]
     conclusion := "第 1 款行政处分未冠以“尚不构成犯罪”限定（与刑事责任并行书写），而第 2 款明文将行政处分限定于“尚不构成犯罪”分支；且第 2 款较第 11 条第 1 款增列了“个人隐私”保护客体。"
     scopeNote := "仅忠实呈现两款条文结构不对称，实务中公职人员受刑罚后的开除等政务处分另受《公职人员政务处分法》调整。"
     externalFacts := ["是否系银行业监督管理机构监管工作人员、是否发生违纪违法行为、是否构成犯罪。"] },
   fun isStaff isPara2 violated constitutesCrime =>
     let base := BankingSupervisionOrg.inScope isStaff violated
     if isPara2 then (base.and constitutesCrime.not, base.and constitutesCrime)
     else (base, base.and constitutesCrime)⟩

/-- **条内不对称定理**：构成犯罪时，按第 43 条条文字面结构，第 1 款仍保留行政处分项，而第 2 款将行政处分限定为“尚不构成犯罪”分支。 -/
theorem art43_para1_vs_para2_criminal_gate_asymmetry :
    art43StaffLiability.expected .established false .established .established =
      (.established, .established) ∧
    art43StaffLiability.expected .established true .established .established =
      (.negated, .established) ∧
    art43StaffLiability.expected .established true .established .negated =
      (.established, .negated) := by
  decide

/-- 第 44 条评估结果（强制取缔与非犯罪条件下的没收、精确整数分罚款区间）。 -/
@[legal_auxiliary "第 44 条非法银行业务处罚评估结果记录"]
structure Art44Outcome where
  mandatoryShutdown : Bool
  criminalProsecution : Bool
  confiscateIllegalGain : Bool
  adminFineRange : Option FineRangeFen
  deriving DecidableEq, Repr

/-- 第 44 条：擅自设立银行业金融机构或者非法从事银行业金融机构的业务活动。
无论是否构成犯罪，均由国务院银行业监督管理机构予以取缔；构成犯罪的依法追究刑事责任；
尚不构成犯罪的，没收违法所得，违法所得 50 万元（`50,000,000` 分）以上并处 1 倍至 5 倍罚款，
没有违法所得或不足 50 万元处 50 万元至 200 万元罚款。 -/
@[legal_model] def art44UnauthorizedBankingPenalty :
    LegalModel (Bool → Bool → Nat → Bool → Option Art44Outcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_035", "2007-01-01"⟩ (.ordinary 44) "1"
        "擅自设立银行业金融机构或者非法从事银行业金融机构的业务活动的，由国务院银行业监督管理机构予以取缔；构成犯罪的，依法追究刑事责任；尚不构成犯罪的，由国务院银行业监督管理机构没收违法所得，违法所得五十万元以上的，并处违法所得一倍以上五倍以下罚款；没有违法所得或者违法所得不足五十万元的，处五十万元以上二百万元以下罚款。"
     methods := [.literal]
     conclusion := "擅自设立或非法经营任一成立即由国务院银行业监督管理机构强制取缔；仅在尚不构成犯罪时触发没收违法所得及 50 万元分界罚款；50 万元分界处上限存在 +50 万元（+50,000,000 分）非连续断崖跃升。"
     scopeNote := "处罚权限归属国务院银行业监督管理机构，所有金额以精确整数分计算。" },
   fun unauthorizedSetup illegalBusiness gainFen constitutesCrime =>
     if !(unauthorizedSetup || illegalBusiness) then none
     else if constitutesCrime then
       some { mandatoryShutdown := true, criminalProsecution := true,
              confiscateIllegalGain := false, adminFineRange := none }
     else
       let range : FineRangeFen :=
         if 50000000 ≤ gainFen then ⟨gainFen, 5 * gainFen⟩
         else ⟨50000000, 200000000⟩
       some { mandatoryShutdown := true, criminalProsecution := false,
              confiscateIllegalGain := 0 < gainFen, adminFineRange := some range }⟩

theorem art44_upper_bound_500k_cliff :
    art44UnauthorizedBankingPenalty.expected true false 49999999 false =
      some ⟨true, false, true, some ⟨50000000, 200000000⟩⟩ ∧
    art44UnauthorizedBankingPenalty.expected true false 50000000 false =
      some ⟨true, false, true, some ⟨50000000, 250000000⟩⟩ ∧
    art44UnauthorizedBankingPenalty.expected true false 50000000 true =
      some ⟨true, true, false, none⟩ := by
  decide

/-- 第 44 条全分量全称双档刻画：对任意擅自设立/非法经营标志、违法所得 `g` 与犯罪标志 `c`，
完整锁定不触发、构罪移送及非犯罪下低档（`< 50 万元`）与高档（`≥ 50 万元`，一倍至五倍）全部四个输出字段。 -/
theorem art44UnauthorizedBankingPenalty_spec (u il : Bool) (g : Nat) (c : Bool) :
    (u = false → il = false → art44UnauthorizedBankingPenalty.expected u il g c = none) ∧
    ((u = true ∨ il = true) → c = true →
      art44UnauthorizedBankingPenalty.expected u il g c =
        some ⟨true, true, false, none⟩) ∧
    ((u = true ∨ il = true) → c = false → g < 50000000 →
      art44UnauthorizedBankingPenalty.expected u il g c =
        some ⟨true, false, decide (0 < g), some ⟨50000000, 200000000⟩⟩) ∧
    ((u = true ∨ il = true) → c = false → 50000000 ≤ g →
      art44UnauthorizedBankingPenalty.expected u il g c =
        some ⟨true, false, true, some ⟨g, 5 * g⟩⟩) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hu hil; simp [art44UnauthorizedBankingPenalty, hu, hil]
  · intro hor hc
    rcases hor with rfl | rfl <;> simp [art44UnauthorizedBankingPenalty, hc]
  · intro hor hc hlt
    have hnot : ¬ (50000000 ≤ g) := by omega
    rcases hor with rfl | rfl <;> simp [art44UnauthorizedBankingPenalty, hc, hnot]
  · intro hor hc hge
    have hpos : 0 < g := by omega
    rcases hor with rfl | rfl <;> simp [art44UnauthorizedBankingPenalty, hc, hge, hpos]

/-- 第 45 条明列的银行业金融机构四类重大行政违法行为。 -/
@[legal_model, legal_non_action] inductive Art45Violation where
  | unapprovedBranchEstablishment
  | unapprovedChangeOrTermination
  | unapprovedOrUnfiledBusiness
  | unlawfulInterestRateChange
  deriving DecidableEq, Repr

@[legal_model] def art45Violations : LegalModel (List Art45Violation) :=
  ⟨{ source := .inEdition ⟨"cn_05_035", "2007-01-01"⟩ (.ordinary 45) "1"
        "银行业金融机构有下列情形之一，由国务院银行业监督管理机构责令改正，有违法所得的，没收违法所得，违法所得五十万元以上的，并处违法所得一倍以上五倍以下罚款；没有违法所得或者违法所得不足五十万元的，处五十万元以上二百万元以下罚款；情节特别严重或者逾期不改正的，可以责令停业整顿或者吊销其经营许可证；构成犯罪的，依法追究刑事责任：（一）未经批准设立分支机构的；（二）未经批准变更、终止的；（三）违反规定从事未经批准或者未备案的业务活动的；（四）违反规定提高或者降低存款利率、贷款利率的。"
     methods := [.literal]
     conclusion := "四类重大违法行为适用与第 44 条相同的 50 万元分界罚款结构，但另增责令改正、有违法所得才没收、情节特别严重或逾期不改可责令停业整顿或吊销经营许可证。"
     scopeNote := "条文未在罚款前写入“尚不构成犯罪”，与第 44 条形成明文差异（实务行政罚款与罚金折抵受《行政处罚法》第 35 条调整）。" },
   [.unapprovedBranchEstablishment, .unapprovedChangeOrTermination,
    .unapprovedOrUnfiledBusiness, .unlawfulInterestRateChange]⟩

@[legal_model] def art45ViolationsMapping : LegalModel.EnumerationMapping art45Violations :=
  { entries := [
      ("未经批准设立分支机构的", [.unapprovedBranchEstablishment]),
      ("未经批准变更、终止的", [.unapprovedChangeOrTermination]),
      ("违反规定从事未经批准或者未备案的业务活动的", [.unapprovedOrUnfiledBusiness]),
      ("违反规定提高或者降低存款利率、贷款利率的", [.unlawfulInterestRateChange])
    ] }

/-- 第 45–46 条持牌银行业金融机构行政处罚评估结果记录。 -/
@[legal_auxiliary "第 45–46 条银行业金融机构处罚结果记录"]
structure InstitutionalPenaltyOutcome where
  orderRectification : Bool
  confiscateIllegalGain : Bool
  fineRange : FineRangeFen
  maySuspendOrRevokeLicense : Bool
  criminalProsecution : Bool
  deriving DecidableEq, Repr

/-- 第 45 条：四类持牌机构重大违法的精确整数分罚款与加重制裁评估。 -/
@[legal_model] def art45MajorInstitutionalPenalty :
    LegalModel (Art45Violation → Nat → Bool → Bool → Bool → InstitutionalPenaltyOutcome) :=
  ⟨{ source := art45Violations.reading.source
     methods := [.literal]
     conclusion := "责令改正与罚款直接适用；有违法所得（`gainFen > 0`）方触发没收；情节特别严重或逾期不改任一成立方可责令停业整顿或吊销经营许可证；50 万元分界处上限发生 +50 万元跃升。"
     scopeNote := "处罚主体为国务院银行业监督管理机构；金额单位为精确整数分。" },
   fun _ gainFen severelySerious overdueUncured constitutesCrime =>
     let range : FineRangeFen :=
       if 50000000 ≤ gainFen then ⟨gainFen, 5 * gainFen⟩
       else ⟨50000000, 200000000⟩
     { orderRectification := true
       confiscateIllegalGain := 0 < gainFen
       fineRange := range
       maySuspendOrRevokeLicense := severelySerious || overdueUncured
       criminalProsecution := constitutesCrime }⟩

theorem art45_cliff_and_escalation (v : Art45Violation) (s o c : Bool) :
    (art45MajorInstitutionalPenalty.expected v 49999999 s o c).fineRange = ⟨50000000, 200000000⟩ ∧
    (art45MajorInstitutionalPenalty.expected v 50000000 s o c).fineRange = ⟨50000000, 250000000⟩ ∧
    ((art45MajorInstitutionalPenalty.expected v 0 s o c).maySuspendOrRevokeLicense = true ↔
      s = true ∨ o = true) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [art45MajorInstitutionalPenalty]
  · simp [art45MajorInstitutionalPenalty]
  · cases s <;> cases o <;> simp [art45MajorInstitutionalPenalty]

/-- 第 45 条全分量全称双档刻画：对任意四类违法、违法所得 `g` 及特别严重/逾期不改/构罪标志，
完整锁定责令改正、没收违法所得、低档/高档（一倍至五倍）罚款区间、停业吊销授权及刑事责任全部五项字段。 -/
theorem art45MajorInstitutionalPenalty_spec (v : Art45Violation) (g : Nat) (s o c : Bool) :
    (g < 50000000 →
      art45MajorInstitutionalPenalty.expected v g s o c =
        { orderRectification := true
          confiscateIllegalGain := decide (0 < g)
          fineRange := ⟨50000000, 200000000⟩
          maySuspendOrRevokeLicense := s || o
          criminalProsecution := c }) ∧
    (50000000 ≤ g →
      art45MajorInstitutionalPenalty.expected v g s o c =
        { orderRectification := true
          confiscateIllegalGain := true
          fineRange := ⟨g, 5 * g⟩
          maySuspendOrRevokeLicense := s || o
          criminalProsecution := c }) := by
  constructor
  · intro hlt
    have hnot : ¬ (50000000 ≤ g) := by omega
    simp [art45MajorInstitutionalPenalty, hnot]
  · intro hge
    have hpos : 0 < g := by omega
    simp [art45MajorInstitutionalPenalty, hge, hpos]

/-- **条间不对称定理（第 44 条 vs 第 45 条刑行罚款前置条件差异）**：
在违法所得 50 万元且构成犯罪时，第 44 条明文将没收与罚款限定于“尚不构成犯罪”（返回 `none`），
而第 45 条条文将“构成犯罪的，依法追究刑事责任”置于段末、未对前置行政罚款加注“尚不构成犯罪”排除条件。 -/
theorem art44_vs_art45_criminal_fine_text_asymmetry (v : Art45Violation) :
    (art44UnauthorizedBankingPenalty.expected true false 50000000 true).map (·.adminFineRange) =
      some none ∧
    (art45MajorInstitutionalPenalty.expected v 50000000 false false true).fineRange =
      ⟨50000000, 250000000⟩ := by
  refine ⟨rfl, ?_⟩
  simp [art45MajorInstitutionalPenalty]

/-- 第 46 条明列的银行业金融机构六类监管违法行为。 -/
@[legal_model, legal_non_action] inductive Art46Violation where
  | unreviewedExecutiveAppointment
  | obstructSupervisionOrInspection
  | falseOrConcealedReports
  | nonCompliantInfoDisclosure
  | seriousPrudentialBreach
  | refuseArt37Measures
  deriving DecidableEq, Repr

@[legal_model] def art46Violations : LegalModel (List Art46Violation) :=
  ⟨{ source := .inEdition ⟨"cn_05_035", "2007-01-01"⟩ (.ordinary 46) "1"
        "银行业金融机构有下列情形之一，由国务院银行业监督管理机构责令改正，并处二十万元以上五十万元以下罚款；情节特别严重或者逾期不改正的，可以责令停业整顿或者吊销其经营许可证；构成犯罪的，依法追究刑事责任：（一）未经任职资格审查任命董事、高级管理人员的；（二）拒绝或者阻碍非现场监管或者现场检查的；（三）提供虚假的或者隐瞒重要事实的报表、报告等文件、资料的；（四）未按照规定进行信息披露的；（五）严重违反审慎经营规则的；（六）拒绝执行本法第三十七条规定的措施的。"
     methods := [.literal]
     conclusion := "六类行为均触发责令改正并立即处 20 万元至 50 万元罚款（无先改免罚宽限期）；情节特别严重或逾期不改可责令停业整顿或吊销经营许可证。"
     scopeNote := "第 3 项虚假或隐瞒报表与第 47 条未按规定提供报表形成“立即重罚 vs 逾期才罚”的明确分档。" },
   [.unreviewedExecutiveAppointment, .obstructSupervisionOrInspection,
    .falseOrConcealedReports, .nonCompliantInfoDisclosure,
    .seriousPrudentialBreach, .refuseArt37Measures]⟩

@[legal_model] def art46ViolationsMapping : LegalModel.EnumerationMapping art46Violations :=
  { entries := [
      ("未经任职资格审查任命董事、高级管理人员的", [.unreviewedExecutiveAppointment]),
      ("拒绝或者阻碍非现场监管或者现场检查的", [.obstructSupervisionOrInspection]),
      ("提供虚假的或者隐瞒重要事实的报表、报告等文件、资料的", [.falseOrConcealedReports]),
      ("未按照规定进行信息披露的", [.nonCompliantInfoDisclosure]),
      ("严重违反审慎经营规则的", [.seriousPrudentialBreach]),
      ("拒绝执行本法第三十七条规定的措施的", [.refuseArt37Measures])
    ] }

/-- 第 46 条：六类违法行为的即时 20 万–50 万罚款与加重停业/吊销评估。 -/
@[legal_model] def art46ModerateInstitutionalPenalty :
    LegalModel (Art46Violation → Bool → Bool → Bool → InstitutionalPenaltyOutcome) :=
  ⟨{ source := art46Violations.reading.source
     methods := [.literal]
     conclusion := "一经查实即责令改正并处 20 万元至 50 万元（`20,000,000`–`50,000,000` 分）罚款；情节特别严重或逾期不改可停业整顿或吊销许可证（可选项“可以”）；构成犯罪的依法追究刑事责任。"
     scopeNote := "第 46 条正文自身未单列没收违法所得分句（`confiscateIllegalGain = false` 仅反映本条明文，不排除另依其他条款处理），情节特别严重或逾期不改时停业整顿或吊销经营许可证保留为裁量可选项（“可以”），处罚主体为国务院银行业监督管理机构。" },
   fun _ severelySerious overdueUncured constitutesCrime =>
     { orderRectification := true
       confiscateIllegalGain := false
       fineRange := ⟨20000000, 50000000⟩
       maySuspendOrRevokeLicense := severelySerious || overdueUncured
       criminalProsecution := constitutesCrime }⟩

/-- 第 46 条全五分量全称定理：对任意六类违法类别（`v`）、是否情节特别严重（`s`）、是否逾期不改（`o`）与是否构成犯罪（`c`），
分别锁定五个输出字段等式：`orderRectification = true`、`confiscateIllegalGain = false`（仅指本条自身明文未单列没收）、
`fineRange = ⟨20000000, 50000000⟩`、`maySuspendOrRevokeLicense = (s || o)`（可选停业整顿或吊销许可证）与 `criminalProsecution = c`。 -/
theorem art46_immediate_fine_and_escalation (v : Art46Violation) (s o c : Bool) :
    (art46ModerateInstitutionalPenalty.expected v s o c).orderRectification = true ∧
    (art46ModerateInstitutionalPenalty.expected v s o c).confiscateIllegalGain = false ∧
    (art46ModerateInstitutionalPenalty.expected v s o c).fineRange = ⟨20000000, 50000000⟩ ∧
    (art46ModerateInstitutionalPenalty.expected v s o c).maySuspendOrRevokeLicense = (s || o) ∧
    ((art46ModerateInstitutionalPenalty.expected v s o c).maySuspendOrRevokeLicense = true ↔
      s = true ∨ o = true) ∧
    (art46ModerateInstitutionalPenalty.expected v s o c).criminalProsecution = c := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, rfl⟩
  cases s <;> cases o <;> simp [art46ModerateInstitutionalPenalty]

/-- 第 47 条：不按照规定提供报表、报告等文件、资料的两阶段宽限罚款规则。
输入：`nonCompliantReporting`（是否未按规定提供）、`overdueUncured`（是否经责令改正后逾期不改）。
返回 `(是否责令改正, 触发罚款区间（未逾期则无罚款 `none`，逾期不改处 10 万–30 万元）)`。 -/
@[legal_model] def art47ReportingFailurePenalty :
    LegalModel (Bool → Bool → Bool × Option FineRangeFen) :=
  ⟨{ source := .inEdition ⟨"cn_05_035", "2007-01-01"⟩ (.ordinary 47) "1"
        "银行业金融机构不按照规定提供报表、报告等文件、资料的，由银行业监督管理机构责令改正，逾期不改正的，处十万元以上三十万元以下罚款。"
     methods := [.literal]
     conclusion := "先由银行业监督管理机构责令改正；按期改正者不产生本条罚款，仅逾期不改正者处 10 万元至 30 万元（`10,000,000`–`30,000,000` 分）罚款。"
     scopeNote := "处罚主体写作“银行业监督管理机构”（含授权派出机构），区别于第 44–46 条的“国务院银行业监督管理机构”。" },
   fun nonCompliantReporting overdueUncured =>
     if !nonCompliantReporting then (false, none)
     else if overdueUncured then (true, some ⟨10000000, 30000000⟩)
     else (true, none)⟩

/-- 第 46(1.3) 条与第 47 条报表违法分档边界对比与全五分量复验：
未按规定报送若按期改正可免于第 47 条罚款；提供虚假或隐瞒重要事实报表依第 46 条须立即责令改正并处 20 万–50 万元罚款（本条自身未单列没收）；
同时复验“未达特别严重、未逾期、不构罪”与“情节特别严重但不构罪（仅停吊可选开启、刑责仍为假）”两类完整五分量结果。 -/
theorem art47_cure_safe_harbor_vs_art46_immediate_fine :
    art47ReportingFailurePenalty.expected true false = (true, none) ∧
    art47ReportingFailurePenalty.expected true true = (true, some ⟨10000000, 30000000⟩) ∧
    art46ModerateInstitutionalPenalty.expected .falseOrConcealedReports false false false =
      { orderRectification := true
        confiscateIllegalGain := false
        fineRange := ⟨20000000, 50000000⟩
        maySuspendOrRevokeLicense := false
        criminalProsecution := false } ∧
    art46ModerateInstitutionalPenalty.expected .falseOrConcealedReports true false false =
      { orderRectification := true
        confiscateIllegalGain := false
        fineRange := ⟨20000000, 50000000⟩
        maySuspendOrRevokeLicense := true
        criminalProsecution := false } := by
  decide

/-- 第 48 条明列的针对直接责任人员的三项并行追责措施类别。 -/
@[legal_model, legal_non_action] inductive Art48PersonalMeasure where
  | orderInstitutionalDiscipline
  | warningAndPersonalFine
  | disqualificationAndIndustryBan
  deriving DecidableEq, Repr

@[legal_model] def art48PersonalMeasures : LegalModel (List Art48PersonalMeasure) :=
  ⟨{ source := .inEdition ⟨"cn_05_035", "2007-01-01"⟩ (.ordinary 48) "1"
        "银行业金融机构违反法律、行政法规以及国家有关银行业监督管理规定的，银行业监督管理机构除依照本法第四十四条至第四十七条规定处罚外，还可以区别不同情形，采取下列措施：（一）责令银行业金融机构对直接负责的董事、高级管理人员和其他直接责任人员给予纪律处分；（二）银行业金融机构的行为尚不构成犯罪的，对直接负责的董事、高级管理人员和其他直接责任人员给予警告，处五万元以上五十万元以下罚款；（三）取消直接负责的董事、高级管理人员一定期限直至终身的任职资格，禁止直接负责的董事、高级管理人员和其他直接责任人员一定期限直至终身从事银行业工作。"
     methods := [.literal]
     conclusion := "三项措施分别对应纪律处分责令、警告及 5 万–50 万元个人罚款、以及任职资格取消和行业禁入；仅第 2 项明文以“银行业金融机构的行为尚不构成犯罪”为前提。"
     scopeNote := "第 3 项中取消任职资格对象为直接负责的董事和高级管理人员，禁止从事银行业工作覆盖上述人员及其他直接责任人员。" },
   [.orderInstitutionalDiscipline, .warningAndPersonalFine, .disqualificationAndIndustryBan]⟩

@[legal_model] def art48PersonalMeasuresMapping :
    LegalModel.EnumerationMapping art48PersonalMeasures :=
  { entries := [
      ("给予纪律处分", [.orderInstitutionalDiscipline]),
      ("给予警告，处五万元以上五十万元以下罚款", [.warningAndPersonalFine]),
      ("取消直接负责的董事、高级管理人员", [.disqualificationAndIndustryBan])
    ] }

/-- 第 48 条：评估在机构违法（且给定是否构成犯罪）情形下，三类个人追责措施的可适用性与第 2 项罚款区间。
返回 `(该项措施是否可用, 若选第 2 项且可用时的个人罚款区间)`。 -/
@[legal_model] def art48PersonalMeasureEligibility :
    LegalModel (Bool → Bool → Art48PersonalMeasure → Bool × Option FineRangeFen) :=
  ⟨{ source := art48PersonalMeasures.reading.source
     methods := [.literal]
     conclusion := "当银行业金融机构违法行为已构成犯罪时，第 1 项纪律处分责令与第 3 项取消任职资格/行业禁入仍可依法适用，但第 2 项对直接责任人员的警告与 5 万–50 万元行政罚款被条文“尚不构成犯罪”要件阻断。"
     scopeNote := "是否实际采取由银行业监督管理机构区别不同情形裁量决定。" },
   fun institutionViolated institutionCrime measure =>
     if !institutionViolated then (false, none)
     else
       match measure with
       | .orderInstitutionalDiscipline => (true, none)
       | .warningAndPersonalFine =>
         if institutionCrime then (false, none)
         else (true, some ⟨5000000, 50000000⟩)
       | .disqualificationAndIndustryBan => (true, none)⟩

/-- **核心条内不对称定理（第 48 条个人罚款的刑事阻断边界）**：
机构违法行为已构成犯罪时，监管机构仍可适用第 48(1.1) 纪律处分责令与第 48(1.3) 取消任职资格/行业禁入，
但不能依第 48(1.2) 对直接责任人员处以 5 万–50 万元行政罚款。 -/
theorem art48_item2_barred_when_institution_crime :
    art48PersonalMeasureEligibility.expected true true .orderInstitutionalDiscipline = (true, none) ∧
    art48PersonalMeasureEligibility.expected true true .disqualificationAndIndustryBan = (true, none) ∧
    art48PersonalMeasureEligibility.expected true true .warningAndPersonalFine = (false, none) ∧
    art48PersonalMeasureEligibility.expected true false .warningAndPersonalFine =
      (true, some ⟨5000000, 50000000⟩) := by
  decide

/-- 第 48 条全分量全称刻画：对任意机构违法、机构构罪标志与三类个人处分措施，完整锁定可用性与个人罚款区间。 -/
theorem art48PersonalMeasureEligibility_spec (violated instCrime : Bool) (m : Art48PersonalMeasure) :
    (violated = false → art48PersonalMeasureEligibility.expected violated instCrime m = (false, none)) ∧
    (violated = true → m = .orderInstitutionalDiscipline →
      art48PersonalMeasureEligibility.expected violated instCrime m = (true, none)) ∧
    (violated = true → m = .disqualificationAndIndustryBan →
      art48PersonalMeasureEligibility.expected violated instCrime m = (true, none)) ∧
    (violated = true → m = .warningAndPersonalFine → instCrime = true →
      art48PersonalMeasureEligibility.expected violated instCrime m = (false, none)) ∧
    (violated = true → m = .warningAndPersonalFine → instCrime = false →
      art48PersonalMeasureEligibility.expected violated instCrime m =
        (true, some ⟨5000000, 50000000⟩)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hv; simp [art48PersonalMeasureEligibility, hv]
  · intro hv hm; simp [art48PersonalMeasureEligibility, hv, hm]
  · intro hv hm; simp [art48PersonalMeasureEligibility, hv, hm]
  · intro hv hm hc; simp [art48PersonalMeasureEligibility, hv, hm, hc]
  · intro hv hm hc; simp [art48PersonalMeasureEligibility, hv, hm, hc]

/-- 第 49 条：阻碍银行业监督管理机构工作人员依法执行检查、调查职务的治安与刑事责任分流。
返回 `(是否由公安机关给予治安管理处罚, 是否依法追究刑事责任)`。 -/
@[legal_model] def art49ObstructionLiability :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_035", "2007-01-01"⟩ (.ordinary 49) "1"
        "阻碍银行业监督管理机构工作人员依法执行检查、调查职务的，由公安机关依法给予治安管理处罚；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "须以监管人员“依法”执行检查或调查职务为前提（若检查或调查欠缺第 34/42 条法定手续，依法拒绝不构成阻碍）；满足前提时由公安机关给予治安管理处罚，构成犯罪追究刑事责任。"
     scopeNote := "2006 年修正新增“调查”二字衔接第 42 条调查权，对调查职务的适用起始日为 2007-01-01。"
     externalFacts := ["监管人员是否依法执行检查或调查职务、行为人是否实施阻碍行为、是否构成犯罪。"] },
   fun lawfulExecution obstructed constitutesCrime =>
     let base := lawfulExecution.and obstructed
     (base.and constitutesCrime.not, base.and constitutesCrime)⟩

theorem art49_unlawful_inspection_no_obstruction_liability (o c : FactStatus) :
    art49ObstructionLiability.expected .negated o c = (.negated, .negated) ∧
    art49ObstructionLiability.expected .established .established .negated =
      (.established, .negated) ∧
    art49ObstructionLiability.expected .established .established .established =
      (.negated, .established) := by
  cases o <;> cases c <;> decide

/-! ## 跨法结构对照证明（《中国人民银行法》`cn_05_023` ↔ 《银行业监督管理法》`cn_05_035`） -/

/-- **跨法断崖同构定理**：《中国人民银行法》第 46 条与《银行业监督管理法》第 44、45 条共享完全相同的
50 万元违法所得分界罚款公式——在 `49,999,999` 分与 `50,000,000` 分之间，三处条文的下限均连续为 50 万元，
上限均同步发生 `+50 万元`（`200 万元 → 250 万元`）非连续跃升。 -/
theorem cross_law_500k_penalty_cliff_uniformity :
    (art46SupervisoryPenalty.expected .reserveRequirementRules false 49999999 false =
      .pbocResidualPenalty ⟨50000000, 200000000⟩ ⟨5000000, 50000000⟩ true false) ∧
    (art46SupervisoryPenalty.expected .reserveRequirementRules false 50000000 false =
      .pbocResidualPenalty ⟨50000000, 250000000⟩ ⟨5000000, 50000000⟩ true false) ∧
    (art44UnauthorizedBankingPenalty.expected true false 49999999 false =
      some ⟨true, false, true, some ⟨50000000, 200000000⟩⟩) ∧
    (art44UnauthorizedBankingPenalty.expected true false 50000000 false =
      some ⟨true, false, true, some ⟨50000000, 250000000⟩⟩) ∧
    ((art45MajorInstitutionalPenalty.expected .unapprovedBranchEstablishment 49999999 false false false).fineRange =
      ⟨50000000, 200000000⟩) ∧
    ((art45MajorInstitutionalPenalty.expected .unapprovedBranchEstablishment 50000000 false false false).fineRange =
      ⟨50000000, 250000000⟩) := by
  decide

/-- **跨法对称定理**：《中国人民银行法》第 35 条第 2 款与《银行业监督管理法》第 6 条互为镜像，
对两部法律的信息共享机制成立条件完全等价。 -/
theorem cross_law_info_sharing_symmetry (peer other : FactStatus) :
    (reportingAndInfoSharing.expected .established .established peer other).2 =
      bankingInfoSharingDuty.expected peer other := by
  rfl

/-- **跨法管辖范围差定理**：对经国务院银行业监督管理机构批准在境外设立的金融机构，
《银行业监督管理法》第 2 条第 4 款明确纳入监管管辖，而《中国人民银行法》第 52 条两款均要求“在中华人民共和国境内设立”。 -/
theorem cross_law_overseas_jurisdiction_delta :
    supervisoryJurisdiction.expected .negated .established .established .negated none = .established ∧
    art52Coverage.expected .negated (.inl .commercialBank) .established = .negated := by
  decide

/-- **跨法兼职禁令范围差定理**：央行工作人员在“基金会”兼职被《中国人民银行法》第 14 条明确列举禁止；
而《银行业监督管理法》第 10 条仅写“不得在金融机构等企业中兼任职务”，对非企业性质的基金会需借助体系解释另行认定。 -/
theorem cross_law_moonlighting_foundation_delta :
    (PBOCGovernance.staffIntegrityAndMoonlighting.expected .established .negated .negated
      (fun e => if e = .foundation then .established else .negated)).2 = .established ∧
    (BankingSupervisionOrg.staffIntegrityAndMoonlighting.expected .established .negated .negated).2 =
      .negated := by
  decide

end CnLaw.Semantics.Economic.CentralBankAndBankingSupervision.BankingSupervisionLiability
