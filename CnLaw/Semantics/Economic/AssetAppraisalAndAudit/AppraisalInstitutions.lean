import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Kernel.Interpretation

/-!
# 《中华人民共和国资产评估法》评估机构设立备案、执业内控、委托程序与报告免责
2016-07-02 通过，2016-12-01 施行。全国目录编号 `cn_05_047`；
条文逐字核对自固定官方镜像 `法律/资产评估法`（`lexifina/china-law@8cfb75cfc5`）。

## 模块范围与阅读导航
- **第 16 条**：评估机构登记、领取营业执照后 30 日内备案与社会公告，以及对 2018 年机构改革后「工商行政管理部门」旧称承接（候选线索 `737963d09c87`）的多解释对照；
- **第 17 条**：评估机构质量控制制度、内部管理监督责任及接受监督检查如实提供档案义务；
- **第 21 条**：职业风险基金或自愿职业责任保险的选择性风险防范机制；
- **第 22–23 条**：委托人自主选择权、两以上当事人协商委托、法定评估依法选择、委托合同订立、禁止回扣及资料真实完整合法责任；
- **第 25 条**：评估专业人员现场调查、资料收集核查验证与分析整理义务；
- **第 31–32 条**：委托人向行政管理部门或行业协会投诉举报及及时调查答复义务；按法定与报告载明使用范围使用报告及超范围使用的法定免责规则。
-/

namespace CnLaw.Semantics.Economic.AssetAppraisalAndAudit.AppraisalInstitutions

open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.Interpretation

@[legal_auxiliary "三值核验门控：主体或场景未核实时保持未定"]
def gated (valid result : FactStatus) : FactStatus :=
  match valid with
  | .established => result
  | _ => .undetermined

@[legal_auxiliary "三值合取列表折算"]
def allEstablished : List FactStatus → FactStatus
  | [] => .established
  | x :: xs => x.and (allEstablished xs)

@[legal_auxiliary "三值析取成立的等价刻画"]
private theorem or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定成立的等价刻画"]
private theorem not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值合取否定的等价刻画"]
private theorem and_eq_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定为否定的等价刻画"]
private theorem not_eq_negated_iff (a : FactStatus) :
    a.not = .negated ↔ a = .established := by
  cases a <;> decide

/-! ## 第 16 条：评估机构登记、30 日内备案与「工商行政管理部门」旧称多解释对照 -/

/-- 第 16 条评估机构设立登记与 30 日内备案核验输入。
`licenseDate` 为领取营业执照之日，`filingDate` 为向有关评估行政管理部门备案之日；
采用精确日差 `filingDate.toOrdinal - licenseDate.toOrdinal ≤ 30`（且 `licenseDate ≤ filingDate`）。 -/
@[legal_model] structure InstitutionFilingInput where
  registeredWithAuthority : FactStatus
  licenseDate : Ymd
  filingDate : Option Ymd
  publiclyAnnounced : FactStatus

/-- 第 16 条核查结果：分别报告登记、30 日内备案及时性与备案社会公告三项义务状态。 -/
@[legal_model] structure InstitutionFilingResult where
  registrationDone : FactStatus
  filingTimely : FactStatus
  announcementDone : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def assessInstitutionFiling :
    LegalModel (InstitutionFilingInput → InstitutionFilingResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_047", "2016-12-01", 16, "1"⟩,
        "设立评估机构，应当向工商行政管理部门申请办理登记。评估机构应当自领取营业执照之日起三十日内向有关评估行政管理部门备案。评估行政管理部门应当及时将评估机构备案情况向社会公告。"⟩
     methods := [.literal]
     conclusion := "设立登记、领取营业执照之日起 30 日内向有关评估行政管理部门备案以及行政管理部门及时公告，三项义务分别核查；第 30 日备案及时，第 31 日逾期。"
     scopeNote := "日期无效、未备案或备案日早于领照日时，备案及时性保留未定或否定（见具体分支）；未按规定备案的法律责任见第 47 条第 2 款。"
     assumptions := ["“自领取营业执照之日起三十日内”按公历日计，领照当日记第 0 日，满第 30 日为最后及时日。"]
     externalFacts := ["市场主体登记事实、营业执照领取公历日期、向评估行政管理部门备案公历日期、社会公告事实。"] },
   fun inp =>
     let timely :=
       if !inp.licenseDate.valid then FactStatus.undetermined
       else match inp.filingDate with
         | none => .negated
         | some fDay =>
           if !fDay.valid || fDay.lt inp.licenseDate then .undetermined
           else FactStatus.ofBool (decide (fDay.toOrdinal - inp.licenseDate.toOrdinal ≤ 30))
     ⟨inp.registeredWithAuthority, timely, inp.publiclyAnnounced⟩⟩

theorem art16_filing_thirty_day_boundary :
    let lic : Ymd := { year := 2025, month := 3, day := 1 }
    let day30 : Ymd := { year := 2025, month := 3, day := 31 }
    let day31 : Ymd := { year := 2025, month := 4, day := 1 }
    (assessInstitutionFiling.expected ⟨.established, lic, some day30, .established⟩).filingTimely =
      .established ∧
    (assessInstitutionFiling.expected ⟨.established, lic, some day31, .established⟩).filingTimely =
      .negated ∧
    (assessInstitutionFiling.expected ⟨.established, lic, none, .negated⟩).filingTimely =
      .negated := by
  decide

theorem art16_filing_timely_iff (reg ann : FactStatus) (lic fDay : Ymd)
    (hvl : lic.valid = true) (hvf : fDay.valid = true) (hord : fDay.lt lic = false) :
    (assessInstitutionFiling.expected ⟨reg, lic, some fDay, ann⟩).filingTimely = .established ↔
      fDay.toOrdinal - lic.toOrdinal ≤ 30 := by
  by_cases h : fDay.toOrdinal ≤ 30 + lic.toOrdinal <;>
    simp [assessInstitutionFiling, hvl, hvf, hord, FactStatus.ofBool, h]

/-- 第 16 条「工商行政管理部门」旧称核查场景：
分别记录申请人向原工商行政管理部门（2018 年机构改革前）或市场监督管理部门（2018 年机构改革后）办理登记。 -/
@[legal_model] structure RegistrationForumFacts where
  submittedToLegacyAIC : Bool
  submittedToMarketRegulation : Bool

/-- 2016 年文义读法（改革前原文直接指向工商行政管理部门）与 2018 年机构改革及
《市场主体登记管理条例》（2022-03-01 施行）承接读法（指向市场监督管理部门）的并列候选解释。
对应候选线索 `737963d09c87`：旧称沿用构成成文法条文字滞后，但在现行法体系下登记职能已由市场监管部门明确承接，
不导致评估机构无处登记。 -/
@[legal_model] def art16RegistrationForumCandidates :
    LegalModel (Candidate RegistrationForumFacts × Candidate RegistrationForumFacts) :=
  ⟨{ source := assessInstitutionFiling.reading.source
     methods := [.literal, .systematic, .historical]
     supporting := [
       ⟨⟨⟨.pending "market-entity-reg-2021" "中华人民共和国市场主体登记管理条例", "2022-03-01", 5, "1"⟩,
         "国务院市场监督管理部门主管全国市场主体登记管理工作。"⟩,
        .companionNorm, "2018 年国务院机构改革及 2021 年登记管理条例确认由市场监督管理部门承接市场主体登记职能。"⟩]
     conclusion := "条文沿用 2016 年旧称“工商行政管理部门”，按纯字面与按 2018 年改革后有权承接口径在市场监督管理部门受理登记情形下结论分歧；现行有效规则集以机构改革与《市场主体登记管理条例》承接为准。"
     scopeNote := "仅刻画第 16 条登记机关名称滞后与现行承接关系，不将此文字滞后夸大为登记程序死锁。"
     externalFacts := ["实际办理市场主体登记的时间（2018 年机构改革前后）与实际受理机关。"] },
   ( { id := "art16_literal_2016_aic"
       provisionId := "cn_05_047#art16.1"
       methods := [.literal]
       basis := { kind := .statutoryText
                  sourceTitle := "中华人民共和国资产评估法（2016）第16条第1款"
                  effectiveDate := some 20161201
                  endDate := some 20180317
                  scopeNote := "2018年国务院机构改革前原文指称工商行政管理部门。" }
       status := .supersededByAuthority
       applies := fun _ => True
       holds := fun f => f.submittedToLegacyAIC = true },
     { id := "art16_post_2018_market_regulation"
       provisionId := "cn_05_047#art16.1"
       methods := [.systematic, .historical]
       basis := { kind := .adminRegulation
                  sourceTitle := "2018年国务院机构改革方案与《市场主体登记管理条例》第2、5条"
                  effectiveDate := some 20180317
                  scopeNote := "原工商行政管理部门市场主体登记职责并入市场监督管理部门。" }
       status := .activeAuthoritative
       applies := fun _ => True
       holds := fun f => f.submittedToMarketRegulation = true } )⟩

theorem art16_stale_agency_name_divergence :
    let pair := art16RegistrationForumCandidates.expected
    DisagreeOn (fun _ => True) pair.1.holds pair.2.holds ∧
    RobustPropertyOn (fun f => f.submittedToMarketRegulation = true)
      [pair.1, pair.2]
      (fun R => ∀ f, f.submittedToMarketRegulation = true → R f) := by
  dsimp only [art16RegistrationForumCandidates]
  refine ⟨⟨⟨false, true⟩, trivial, Or.inr ⟨rfl, by decide⟩⟩, ?_, ?_⟩
  · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), rfl, fun _ _ => trivial⟩
  · intro cand hmem hcurr _ f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · cases hcurr
    · exact hf

/-! ## 第 17 条：评估机构质量控制、内部管理监督与接受检查义务 -/

@[legal_model] structure InstitutionInternalDuties where
  isInstitution : FactStatus
  independentObjectiveImpartial : FactStatus
  qualityControlSystem : FactStatus
  reportObjectiveTrueReasonable : FactStatus
  internalManagementSystem : FactStatus
  supervisesProfessionals : FactStatus
  acceptsSupervisionInspection : FactStatus
  providesArchivesTruthfully : FactStatus

@[legal_model] structure InstitutionInternalCompliance where
  para1QualityDuty : FactStatus
  para2ManagementDuty : FactStatus
  para3InspectionDuty : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def assessInstitutionInternalDuties :
    LegalModel (InstitutionInternalDuties → InstitutionInternalCompliance) :=
  ⟨{ source := ⟨⟨.registered "cn_05_047", "2016-12-01", 17, "1"⟩,
        "评估机构应当依法独立、客观、公正开展业务，建立健全质量控制制度，保证评估报告的客观、真实、合理。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_05_047", "2016-12-01", 17, "2"⟩,
         "评估机构应当建立健全内部管理制度，对本机构的评估专业人员遵守法律、行政法规和评估准则的情况进行监督，并对其从业行为负责。"⟩,
        .relatedProvision, "第 17 条第 2 款内部管理与监督责任。"⟩,
       ⟨⟨⟨.registered "cn_05_047", "2016-12-01", 17, "3"⟩,
         "评估机构应当依法接受监督检查，如实提供评估档案以及相关情况。"⟩,
        .relatedProvision, "第 17 条第 3 款接受监督检查与如实提供档案义务。"⟩]
     conclusion := "第 17 条三款分别确立质量控制、内部人员管理监督与接受监督检查如实供档三项独立义务，逐款核查互不替代。"
     scopeNote := "仅核对第 17 条三款合规状态；疏于管理造成不良后果的处罚见第 47 条第 1 款第 9 项。"
     externalFacts := ["评估机构主体身份及各款制度建立、监督实施与配合检查事实。"] },
   fun f =>
     ⟨gated f.isInstitution (allEstablished
        [f.independentObjectiveImpartial, f.qualityControlSystem, f.reportObjectiveTrueReasonable]),
      gated f.isInstitution (allEstablished [f.internalManagementSystem, f.supervisesProfessionals]),
      gated f.isInstitution (allEstablished
        [f.acceptsSupervisionInspection, f.providesArchivesTruthfully])⟩⟩

theorem art17_three_duties_iff (f : InstitutionInternalDuties)
    (hi : f.isInstitution = .established) :
    ((assessInstitutionInternalDuties.expected f).para1QualityDuty = .established ↔
      f.independentObjectiveImpartial = .established ∧
      f.qualityControlSystem = .established ∧
      f.reportObjectiveTrueReasonable = .established) ∧
    ((assessInstitutionInternalDuties.expected f).para2ManagementDuty = .established ↔
      f.internalManagementSystem = .established ∧ f.supervisesProfessionals = .established) ∧
    ((assessInstitutionInternalDuties.expected f).para3InspectionDuty = .established ↔
      f.acceptsSupervisionInspection = .established ∧
      f.providesArchivesTruthfully = .established) := by
  cases f with
  | mk inst ind qc rep im sup acc prov =>
    simp only at hi; subst hi
    simp [assessInstitutionInternalDuties, gated, allEstablished, FactStatus.and_eq_established_iff]

/-! ## 第 21 条：职业风险基金或职业责任保险（二选一风险防范机制） -/

@[legal_model] def riskPreventionMechanism :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_047", "2016-12-01", 21, "1"⟩,
        "评估机构根据业务需要建立职业风险基金，或者自愿办理职业责任保险，完善风险防范机制。"⟩
     methods := [.literal]
     conclusion := "评估机构建立职业风险基金或办理职业责任保险任一成立，即具备本条明示的风险防范工具。"
     scopeNote := "仅判断是否具备两类工具之一，不替行业协会（第 36 条第 5 项）评定具体基金计提比例或保额充分性。"
     externalFacts := ["评估机构主体身份、是否建立职业风险基金、是否办理职业责任保险。"] },
   fun isInst hasRiskFund hasLiabilityInsurance =>
     gated isInst (hasRiskFund.or hasLiabilityInsurance)⟩

theorem art21_risk_mechanism_iff (i fund ins : FactStatus) :
    riskPreventionMechanism.expected i fund ins = .established ↔
      i = .established ∧ (fund = .established ∨ ins = .established) := by
  cases i <;> simp [riskPreventionMechanism, gated, or_eq_established_iff]

/-! ## 第 22 条：委托人自主选择、多当事人协商与法定评估依法选择 -/

@[legal_model] structure ClientSelectionInput where
  institutionCompliant : FactStatus
  clientAutonomousChoice : FactStatus
  externalIllegalInterference : FactStatus
  partyCount : Nat
  allPartiesConsulted : FactStatus
  isStatutoryAppraisal : FactStatus
  selectedLawfullyForStatutory : FactStatus

@[legal_model] structure ClientSelectionResult where
  autonomousSelectionValid : FactStatus
  jointConsultationRequired : FactStatus
  jointConsultationSatisfied : FactStatus
  statutorySelectionSatisfied : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def assessClientSelection :
    LegalModel (ClientSelectionInput → ClientSelectionResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_047", "2016-12-01", 22, "2"⟩,
        "评估事项涉及两个以上当事人的，由全体当事人协商委托评估机构。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_05_047", "2016-12-01", 22, "1"⟩,
         "委托人有权自主选择符合本法规定的评估机构，任何组织或者个人不得非法限制或者干预。"⟩,
        .relatedProvision, "第 22 条第 1 款自主选择权与反非法干预。"⟩,
       ⟨⟨⟨.registered "cn_05_047", "2016-12-01", 22, "3"⟩,
         "委托开展法定评估业务，应当依法选择评估机构。"⟩,
        .relatedProvision, "第 22 条第 3 款法定评估依法选择义务。"⟩]
     conclusion := "一般委托须选符合本法规定的机构且不受非法限制干预；涉及两个以上当事人（含两人）须由全体当事人协商委托；法定评估须依法选择机构。"
     scopeNote := "两当事人即落入“两个以上”含本数阈值；协商不成时本条未设定默认指定机制，须依其他规范或司法程序处理。"
     externalFacts := ["机构合规性、委托自主性、非法干预、当事人数量、全体协商及法定评估选聘合规事实。"] },
   fun inp =>
     let multiParty := FactStatus.ofBool (decide (2 ≤ inp.partyCount))
     ⟨allEstablished [inp.institutionCompliant, inp.clientAutonomousChoice,
        inp.externalIllegalInterference.not],
      multiParty,
      if 2 ≤ inp.partyCount then inp.allPartiesConsulted else .established,
      match inp.isStatutoryAppraisal with
      | .established => inp.selectedLawfullyForStatutory
      | .negated => .established
      | .undetermined => .undetermined⟩⟩

/-- 第 22 条第 2 款全称定理：对任意两个以上当事人（含两人、三人及任意 `2 ≤ partyCount`），
均须由全体当事人协商委托，且协商履行状态精确等于原始协商事实 `allPartiesConsulted`。 -/
theorem art22_two_parties_requires_consultation (inp : ClientSelectionInput)
    (hp : 2 ≤ inp.partyCount) :
    (assessClientSelection.expected inp).jointConsultationRequired = .established ∧
    (assessClientSelection.expected inp).jointConsultationSatisfied = inp.allPartiesConsulted := by
  simp [assessClientSelection, hp, FactStatus.ofBool]

/-- 第 22 条第 2 款全称定理：对任意不足两人的情形（`partyCount < 2`，即 0 或 1 人），
不触发多当事人共同协商义务，且 `jointConsultationSatisfied` 为 `.established`。 -/
theorem art22_single_party_no_joint_consultation (inp : ClientSelectionInput)
    (hp : inp.partyCount < 2) :
    (assessClientSelection.expected inp).jointConsultationRequired = .negated ∧
    (assessClientSelection.expected inp).jointConsultationSatisfied = .established := by
  have hnot : ¬ (2 ≤ inp.partyCount) := by omega
  simp [assessClientSelection, hnot, FactStatus.ofBool]

/-- 第 22 条第 2 款任意人数双向全称定理：对任意 `inp : ClientSelectionInput`，
完整刻画 `jointConsultationRequired` 与 `jointConsultationSatisfied` 在全部人数上的取值。 -/
theorem art22_joint_consultation_any_party_count (inp : ClientSelectionInput) :
    ((assessClientSelection.expected inp).jointConsultationRequired = .established ↔
      2 ≤ inp.partyCount) ∧
    ((assessClientSelection.expected inp).jointConsultationRequired = .negated ↔
      inp.partyCount < 2) ∧
    (2 ≤ inp.partyCount →
      (assessClientSelection.expected inp).jointConsultationSatisfied = inp.allPartiesConsulted) ∧
    (inp.partyCount < 2 →
      (assessClientSelection.expected inp).jointConsultationSatisfied = .established) := by
  refine ⟨?_, ?_, fun h => (art22_two_parties_requires_consultation inp h).2,
    fun h => (art22_single_party_no_joint_consultation inp h).2⟩
  · simp only [assessClientSelection, FactStatus.ofBool]
    by_cases h : 2 ≤ inp.partyCount <;> simp [h]
  · simp only [assessClientSelection, FactStatus.ofBool]
    by_cases h : 2 ≤ inp.partyCount
    · have hlt : ¬ (inp.partyCount < 2) := by omega
      simp [h, hlt]
    · have hlt : inp.partyCount < 2 := by omega
      simp [h, hlt]

/-- 第 22 条第 3 款法定评估选聘三分支全称定理：对任意 `inp : ClientSelectionInput`，
分别刻画属于法定评估、非属法定评估以及是否属法定评估待查三种情形下 `statutorySelectionSatisfied` 的精确输出。 -/
theorem art22_statutory_selection_three_branches (inp : ClientSelectionInput) :
    (inp.isStatutoryAppraisal = .established →
      (assessClientSelection.expected inp).statutorySelectionSatisfied =
        inp.selectedLawfullyForStatutory) ∧
    (inp.isStatutoryAppraisal = .negated →
      (assessClientSelection.expected inp).statutorySelectionSatisfied = .established) ∧
    (inp.isStatutoryAppraisal = .undetermined →
      (assessClientSelection.expected inp).statutorySelectionSatisfied = .undetermined) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> simp [assessClientSelection, h]

theorem art22_autonomous_selection_iff (inp : ClientSelectionInput) :
    ((assessClientSelection.expected inp).autonomousSelectionValid = .established ↔
      inp.institutionCompliant = .established ∧
      inp.clientAutonomousChoice = .established ∧
      inp.externalIllegalInterference = .negated) ∧
    ((assessClientSelection.expected inp).autonomousSelectionValid = .negated ↔
      inp.institutionCompliant = .negated ∨
      inp.clientAutonomousChoice = .negated ∨
      inp.externalIllegalInterference = .established) := by
  cases inp with
  | mk ic ac inf pc cons st sl =>
    simp [assessClientSelection, allEstablished, FactStatus.and_established,
      FactStatus.and_eq_established_iff, not_eq_established_iff,
      and_eq_negated_iff, not_eq_negated_iff]

/-- 第 22 条三人未协商与法定选聘复验定理（机构合规、选择自主、无非法干预前提下，
程序不合规或待查可与机构资格合格并存，不据此推断合同无效）：
1. 三位当事人未协商、属法定评估且选聘不合法 → 须协商、协商否定、法定选聘否定；
2. 三位当事人未协商、属法定评估且选聘合法性待查 → 须协商、协商否定、法定选聘保留未定；
3. 三位当事人未协商、是否属法定评估待查 → 法定选聘保留未定；
4. 三位当事人未协商、非属法定评估 → 法定选聘不触发障碍（`.established`）。 -/
theorem art22_three_parties_and_statutory_regression :
    assessClientSelection.expected
      ⟨.established, .established, .negated, 3, .negated, .established, .negated⟩ =
      ⟨.established, .established, .negated, .negated⟩ ∧
    assessClientSelection.expected
      ⟨.established, .established, .negated, 3, .negated, .established, .undetermined⟩ =
      ⟨.established, .established, .negated, .undetermined⟩ ∧
    assessClientSelection.expected
      ⟨.established, .established, .negated, 3, .negated, .undetermined, .established⟩ =
      ⟨.established, .established, .negated, .undetermined⟩ ∧
    assessClientSelection.expected
      ⟨.established, .established, .negated, 3, .negated, .negated, .negated⟩ =
      ⟨.established, .established, .negated, .established⟩ := by
  decide

/-! ## 第 23 条：委托合同、付费与禁收回扣、资料真实完整合法责任 -/

@[legal_model] structure ClientContractDuties where
  isClient : FactStatus
  contractConcluded : FactStatus
  rightsDutiesAgreed : FactStatus
  feePaidPerContract : FactStatus
  kickbackSolicitedOrTaken : FactStatus
  materialsTrue : FactStatus
  materialsComplete : FactStatus
  materialsLawful : FactStatus

@[legal_model] structure ClientContractCompliance where
  contractDutyMet : FactStatus
  paymentAndAntiKickbackMet : FactStatus
  materialResponsibilityMet : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def assessClientContractDuties :
    LegalModel (ClientContractDuties → ClientContractCompliance) :=
  ⟨{ source := ⟨⟨.registered "cn_05_047", "2016-12-01", 23, "2"⟩,
        "委托人应当按照合同约定向评估机构支付费用，不得索要、收受或者变相索要、收受回扣。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_05_047", "2016-12-01", 23, "1"⟩,
         "委托人应当与评估机构订立委托合同，约定双方的权利和义务。"⟩,
        .relatedProvision, "第 23 条第 1 款订立委托合同义务。"⟩,
       ⟨⟨⟨.registered "cn_05_047", "2016-12-01", 23, "3"⟩,
         "委托人应当对其提供的权属证明、财务会计信息和其他资料的真实性、完整性和合法性负责。"⟩,
        .relatedProvision, "第 23 条第 3 款资料真实、完整、合法责任。"⟩]
     conclusion := "委托人须订立合同约定权义、按约付费且不得索要/收受或变相索要/收受回扣，并对所供资料的真实性、完整性与合法性三项同时负责。"
     scopeNote := "法定评估中委托人违反本条第 2、3 款触发第 52 条第 1 款行政责任；非法定评估则依第 52 条第 2 款承担民事赔偿责任。"
     externalFacts := ["委托人身份、合同订立与内容、付费与回扣事实、所供资料的真实性/完整性/合法性。"] },
   fun f =>
     ⟨gated f.isClient (f.contractConcluded.and f.rightsDutiesAgreed),
      gated f.isClient (f.feePaidPerContract.and f.kickbackSolicitedOrTaken.not),
      gated f.isClient (allEstablished [f.materialsTrue, f.materialsComplete, f.materialsLawful])⟩⟩

theorem art23_kickback_defeats_payment_compliance (f : ClientContractDuties)
    (hc : f.isClient = .established) (hk : f.kickbackSolicitedOrTaken = .established) :
    (assessClientContractDuties.expected f).paymentAndAntiKickbackMet = .negated := by
  cases f with
  | mk c co rd fp kb mt mc ml =>
    simp only at hc hk; subst hc; subst hk
    cases fp <;> rfl

theorem art23_material_responsibility_iff (f : ClientContractDuties)
    (hc : f.isClient = .established) :
    (assessClientContractDuties.expected f).materialResponsibilityMet = .established ↔
      f.materialsTrue = .established ∧ f.materialsComplete = .established ∧
      f.materialsLawful = .established := by
  cases f with
  | mk c co rd fp kb mt mc ml =>
    simp only at hc; subst hc
    simp [assessClientContractDuties, gated, allEstablished, FactStatus.and_eq_established_iff]

/-! ## 第 25 条：现场调查、资料收集核查验证与分析整理 -/

@[legal_model] structure InvestigationInput where
  isProfessional : FactStatus
  fieldSurveyDone : FactStatus
  materialsCollected : FactStatus
  verifiedAndValidated : FactStatus
  analyzedAndOrganized : FactStatus

@[legal_model] def fieldInvestigationDuty : LegalModel (InvestigationInput → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_047", "2016-12-01", 25, "1"⟩,
        "评估专业人员应当根据评估业务具体情况，对评估对象进行现场调查，收集权属证明、财务会计信息和其他资料并进行核查验证、分析整理，作为评估的依据。"⟩
     methods := [.literal]
     conclusion := "评估专业人员须完成现场调查、资料收集、核查验证及分析整理四项环节，方可作为评估依据。"
     scopeNote := "具体现场调查范围受“根据评估业务具体情况”约束，须结合执业准则外部认定。"
     externalFacts := ["专业人员身份、现场调查、资料收集、核查验证与分析整理完成事实。"] },
   fun f =>
     gated f.isProfessional (allEstablished
       [f.fieldSurveyDone, f.materialsCollected, f.verifiedAndValidated, f.analyzedAndOrganized])⟩

theorem art25_investigation_iff (f : InvestigationInput) :
    fieldInvestigationDuty.expected f = .established ↔
      f.isProfessional = .established ∧ f.fieldSurveyDone = .established ∧
      f.materialsCollected = .established ∧ f.verifiedAndValidated = .established ∧
      f.analyzedAndOrganized = .established := by
  cases f with
  | mk p s c v a =>
    cases p <;>
      simp [fieldInvestigationDuty, gated, allEstablished, FactStatus.and_eq_established_iff]

/-! ## 第 31 条：委托人投诉举报权与受理机关及时调查答复义务 -/

/-- 第 31 条明列的两类投诉举报受理主体。 -/
@[legal_model, legal_non_action] inductive ComplaintRecipient where
  | appraisalAdminDepartment
  | industryAssociation
  deriving DecidableEq, Repr

@[legal_model] def complaintRecipients : LegalModel (List ComplaintRecipient) :=
  ⟨{ source := ⟨⟨.registered "cn_05_047", "2016-12-01", 31, "1"⟩,
        "委托人认为评估机构或者评估专业人员违法开展业务的，可以向有关评估行政管理部门或者行业协会投诉、举报，有关评估行政管理部门或者行业协会应当及时调查处理，并答复委托人。"⟩
     methods := [.literal]
     conclusion := "委托人可向有关评估行政管理部门或行业协会任一主体投诉、举报。"
     scopeNote := "仅列本条明示的两类受理主体；具体内部管辖分工由外部核定。" },
   [.appraisalAdminDepartment, .industryAssociation]⟩

@[legal_model] def complaintRecipientTerms :
    LegalModel.EnumerationMapping complaintRecipients :=
  { entries := [
      ("有关评估行政管理部门", [.appraisalAdminDepartment]),
      ("行业协会", [.industryAssociation])
    ] }

@[legal_model] structure ComplaintHandlingResult where
  mayComplain : FactStatus
  recipientDutyMet : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def assessComplaintHandling :
    LegalModel (FactStatus → FactStatus → Option ComplaintRecipient →
      FactStatus → FactStatus → ComplaintHandlingResult) :=
  ⟨{ source := complaintRecipients.reading.source
     methods := [.literal]
     conclusion := "委托人认为机构或专业人员违法开展业务的，有权向两类明列主体之一投诉举报；受理主体须同时完成及时调查处理并答复委托人，缺一不可。"
     scopeNote := "仅核对投诉权利与受理后的调查处理、答复双项义务；具体办结时限条文未设固定天数，仅称“及时”。"
     externalFacts := ["委托人身份、认为违法开展业务、实际受理主体、及时调查处理及答复委托人事实。"] },
   fun isClient allegesViolation recipient investigated replied =>
     let validRecipient := match recipient with
       | none => FactStatus.undetermined
       | some r => FactStatus.ofBool (decide (r ∈ complaintRecipients.expected))
     let triggered := gated isClient (allegesViolation.and validRecipient)
     ⟨triggered, gated triggered (investigated.and replied)⟩⟩

theorem art31_complaint_duty_iff (r : ComplaintRecipient) (inv rep : FactStatus) :
    (assessComplaintHandling.expected .established .established (some r) inv rep).recipientDutyMet =
        .established ↔
      inv = .established ∧ rep = .established := by
  cases r <;> cases inv <;> cases rep <;> decide

theorem art31_investigation_without_reply_fails (r : ComplaintRecipient) :
    (assessComplaintHandling.expected .established .established (some r)
      .established .negated).recipientDutyMet = .negated := by
  cases r <;> decide

/-! ## 第 32 条：评估报告合法合规使用义务与超范围使用法定免责 -/

@[legal_model] structure ReportUseInput where
  isClientOrUser : FactStatus
  followsLaw : FactStatus
  withinStatedScope : FactStatus

@[legal_model] structure ReportUseResult where
  lawfulUse : FactStatus
  appraiserExempt : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def assessReportUseAndExemption :
    LegalModel (ReportUseInput → ReportUseResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_047", "2016-12-01", 32, "2"⟩,
        "委托人或者评估报告使用人违反前款规定使用评估报告的，评估机构和评估专业人员不承担责任。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_05_047", "2016-12-01", 32, "1"⟩,
         "委托人或者评估报告使用人应当按照法律规定和评估报告载明的使用范围使用评估报告。"⟩,
        .relatedProvision, "第 32 条第 1 款确立依法使用与按载明使用范围使用的双重要件。"⟩]
     conclusion := "合法使用须同时符合法律规定和评估报告载明的使用范围；违反任一项（即违规使用成立）时，评估机构和评估专业人员依第 2 款不承担责任。"
     scopeNote := "第 2 款法定免责仅针对违反第 1 款超范围或违法使用所引发的民事责任争议，不免除评估机构或专业人员出具虚假报告的行政或刑事责任（见第 45、48 条）。"
     externalFacts := ["使用人身份、是否符合法律规定、是否处于报告载明使用范围之内。"] },
   fun inp =>
     let compliant := gated inp.isClientOrUser (inp.followsLaw.and inp.withinStatedScope)
     ⟨compliant, gated inp.isClientOrUser (inp.followsLaw.and inp.withinStatedScope).not⟩⟩

theorem art32_exemption_iff (inp : ReportUseInput) :
    (assessReportUseAndExemption.expected inp).appraiserExempt = .established ↔
      inp.isClientOrUser = .established ∧
      (inp.followsLaw = .negated ∨ inp.withinStatedScope = .negated) := by
  cases inp with
  | mk u l s =>
    cases u <;> cases l <;> cases s <;> decide

theorem art32_compliant_use_no_exemption (u : ReportUseInput)
    (hu : u.isClientOrUser = .established)
    (hl : u.followsLaw = .established) (hs : u.withinStatedScope = .established) :
    (assessReportUseAndExemption.expected u).lawfulUse = .established ∧
    (assessReportUseAndExemption.expected u).appraiserExempt = .negated := by
  cases u with
  | mk usr law sc =>
    simp only at hu hl hs; subst hu; subst hl; subst hs
    exact ⟨rfl, rfl⟩

example :
    [assessInstitutionFiling.reading.source, assessInstitutionInternalDuties.reading.source,
     riskPreventionMechanism.reading.source, assessClientSelection.reading.source,
     assessClientContractDuties.reading.source, fieldInvestigationDuty.reading.source,
     complaintRecipients.reading.source, assessReportUseAndExemption.reading.source].map
      (fun s => (s.provision.article, s.provision.paragraph)) =
    [(16, "1"), (17, "1"), (21, "1"), (22, "2"), (23, "2"), (25, "1"), (31, "1"), (32, "2")] := by
  decide

/-! ## 三态否定与完整刻画补充定理 -/

theorem art16_filing_tristate_iff (inp : InstitutionFilingInput) :
    (assessInstitutionFiling.expected inp).registrationDone = inp.registeredWithAuthority ∧
    (assessInstitutionFiling.expected inp).announcementDone = inp.publiclyAnnounced ∧
    (inp.licenseDate.valid = true → inp.filingDate = none →
      (assessInstitutionFiling.expected inp).filingTimely = .negated) ∧
    (∀ fDay : Ymd, inp.licenseDate.valid = true → inp.filingDate = some fDay →
      fDay.valid = true → fDay.lt inp.licenseDate = false →
      ((assessInstitutionFiling.expected inp).filingTimely = .negated ↔
        30 < fDay.toOrdinal - inp.licenseDate.toOrdinal)) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro hvl hnone
    simp [assessInstitutionFiling, hvl, hnone]
  · intro fDay hvl hf hvf hord
    simp [assessInstitutionFiling, hvl, hf, hvf, hord, FactStatus.ofBool_eq_negated_iff, Nat.not_le]
    omega

theorem art17_three_duties_tristate_iff (f : InstitutionInternalDuties) :
    (f.isInstitution ≠ .established →
      assessInstitutionInternalDuties.expected f = ⟨.undetermined, .undetermined, .undetermined⟩) ∧
    ((assessInstitutionInternalDuties.expected f).para1QualityDuty = .negated ↔
      f.isInstitution = .established ∧
      (f.independentObjectiveImpartial = .negated ∨
       f.qualityControlSystem = .negated ∨
       f.reportObjectiveTrueReasonable = .negated)) ∧
    ((assessInstitutionInternalDuties.expected f).para2ManagementDuty = .negated ↔
      f.isInstitution = .established ∧
      (f.internalManagementSystem = .negated ∨ f.supervisesProfessionals = .negated)) ∧
    ((assessInstitutionInternalDuties.expected f).para3InspectionDuty = .negated ↔
      f.isInstitution = .established ∧
      (f.acceptsSupervisionInspection = .negated ∨ f.providesArchivesTruthfully = .negated)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hne
    cases hi : f.isInstitution
    · exact absurd hi hne
    · simp [assessInstitutionInternalDuties, gated, hi]
    · simp [assessInstitutionInternalDuties, gated, hi]
  · cases hi : f.isInstitution <;>
      simp [assessInstitutionInternalDuties, gated, allEstablished, hi, FactStatus.and_eq_negated_iff]
  · cases hi : f.isInstitution <;>
      simp [assessInstitutionInternalDuties, gated, allEstablished, hi, FactStatus.and_eq_negated_iff]
  · cases hi : f.isInstitution <;>
      simp [assessInstitutionInternalDuties, gated, allEstablished, hi, FactStatus.and_eq_negated_iff]

theorem art21_risk_mechanism_negated_iff (i fund ins : FactStatus) :
    (riskPreventionMechanism.expected i fund ins = .negated ↔
      i = .established ∧ fund = .negated ∧ ins = .negated) ∧
    (i ≠ .established → riskPreventionMechanism.expected i fund ins = .undetermined) := by
  constructor
  · cases i <;> simp [riskPreventionMechanism, gated, FactStatus.or_eq_negated_iff]
  · intro hne
    cases i
    · exact absurd rfl hne
    · rfl
    · rfl

theorem art23_client_contract_duties_tristate_iff (f : ClientContractDuties) :
    (f.isClient ≠ .established →
      assessClientContractDuties.expected f = ⟨.undetermined, .undetermined, .undetermined⟩) ∧
    ((assessClientContractDuties.expected f).contractDutyMet = .established ↔
      f.isClient = .established ∧
      f.contractConcluded = .established ∧ f.rightsDutiesAgreed = .established) ∧
    ((assessClientContractDuties.expected f).contractDutyMet = .negated ↔
      f.isClient = .established ∧
      (f.contractConcluded = .negated ∨ f.rightsDutiesAgreed = .negated)) ∧
    ((assessClientContractDuties.expected f).paymentAndAntiKickbackMet = .established ↔
      f.isClient = .established ∧
      f.feePaidPerContract = .established ∧ f.kickbackSolicitedOrTaken = .negated) ∧
    ((assessClientContractDuties.expected f).paymentAndAntiKickbackMet = .negated ↔
      f.isClient = .established ∧
      (f.feePaidPerContract = .negated ∨ f.kickbackSolicitedOrTaken = .established)) ∧
    ((assessClientContractDuties.expected f).materialResponsibilityMet = .negated ↔
      f.isClient = .established ∧
      (f.materialsTrue = .negated ∨ f.materialsComplete = .negated ∨
       f.materialsLawful = .negated)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hne
    cases hc : f.isClient
    · exact absurd hc hne
    · simp [assessClientContractDuties, gated, hc]
    · simp [assessClientContractDuties, gated, hc]
  · cases hc : f.isClient <;>
      simp [assessClientContractDuties, gated, hc, FactStatus.and_eq_established_iff]
  · cases hc : f.isClient <;>
      simp [assessClientContractDuties, gated, hc, FactStatus.and_eq_negated_iff]
  · cases hc : f.isClient <;>
      simp [assessClientContractDuties, gated, hc, FactStatus.and_eq_established_iff,
        FactStatus.not_eq_established_iff]
  · cases hc : f.isClient <;>
      simp [assessClientContractDuties, gated, hc, FactStatus.and_eq_negated_iff,
        FactStatus.not_eq_negated_iff]
  · cases hc : f.isClient <;>
      simp [assessClientContractDuties, gated, allEstablished, hc, FactStatus.and_eq_negated_iff]

theorem art25_investigation_negated_iff (f : InvestigationInput) :
    (fieldInvestigationDuty.expected f = .negated ↔
      f.isProfessional = .established ∧
      (f.fieldSurveyDone = .negated ∨ f.materialsCollected = .negated ∨
       f.verifiedAndValidated = .negated ∨ f.analyzedAndOrganized = .negated)) ∧
    (f.isProfessional ≠ .established → fieldInvestigationDuty.expected f = .undetermined) := by
  constructor
  · cases hp : f.isProfessional <;>
      simp [fieldInvestigationDuty, gated, allEstablished, hp, FactStatus.and_eq_negated_iff]
  · intro hne
    cases hp : f.isProfessional
    · exact absurd hp hne
    · simp [fieldInvestigationDuty, gated, hp]
    · simp [fieldInvestigationDuty, gated, hp]

theorem art31_complaint_handling_tristate_iff (isClient alleges : FactStatus)
    (recipient : Option ComplaintRecipient) (inv rep : FactStatus) :
    (isClient ≠ .established →
      assessComplaintHandling.expected isClient alleges recipient inv rep =
        ⟨.undetermined, .undetermined⟩) ∧
    ((assessComplaintHandling.expected isClient alleges recipient inv rep).mayComplain = .established ↔
      isClient = .established ∧ alleges = .established ∧ recipient.isSome = true) ∧
    ((assessComplaintHandling.expected isClient alleges recipient inv rep).mayComplain = .negated ↔
      isClient = .established ∧ alleges = .negated) ∧
    ((assessComplaintHandling.expected isClient alleges recipient inv rep).recipientDutyMet = .established ↔
      isClient = .established ∧ alleges = .established ∧ recipient.isSome = true ∧
      inv = .established ∧ rep = .established) ∧
    ((assessComplaintHandling.expected isClient alleges recipient inv rep).recipientDutyMet = .negated ↔
      isClient = .established ∧ alleges = .established ∧ recipient.isSome = true ∧
      (inv = .negated ∨ rep = .negated)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hne
    cases isClient
    · exact absurd rfl hne
    · rfl
    · rfl
  · cases isClient <;> cases recipient with
    | none => simp [assessComplaintHandling, gated, FactStatus.and_eq_established_iff]
    | some r =>
      cases r <;>
        simp [assessComplaintHandling, complaintRecipients, gated,
          FactStatus.and_eq_established_iff, FactStatus.ofBool_eq_established_iff]
  · cases isClient <;> cases recipient with
    | none => simp [assessComplaintHandling, gated, FactStatus.and_eq_negated_iff]
    | some r =>
      cases r <;>
        simp [assessComplaintHandling, complaintRecipients, gated,
          FactStatus.and_eq_negated_iff, FactStatus.ofBool_eq_negated_iff]
  · cases isClient <;> cases alleges <;> cases recipient with
    | none => simp [assessComplaintHandling, gated, FactStatus.and]
    | some r =>
      have hv : FactStatus.ofBool (decide (r ∈ complaintRecipients.expected)) = .established := by
        cases r <;> decide
      simp [assessComplaintHandling, gated, hv, FactStatus.and_eq_established_iff]
      try (cases inv <;> cases rep <;> decide)
  · cases isClient <;> cases alleges <;> cases recipient with
    | none => simp [assessComplaintHandling, gated, FactStatus.and]
    | some r =>
      have hv : FactStatus.ofBool (decide (r ∈ complaintRecipients.expected)) = .established := by
        cases r <;> decide
      simp [assessComplaintHandling, gated, hv]
      try (cases inv <;> cases rep <;> decide)

theorem art32_report_use_and_exemption_tristate_iff (inp : ReportUseInput) :
    (inp.isClientOrUser ≠ .established →
      assessReportUseAndExemption.expected inp = ⟨.undetermined, .undetermined⟩) ∧
    ((assessReportUseAndExemption.expected inp).lawfulUse = .established ↔
      inp.isClientOrUser = .established ∧
      inp.followsLaw = .established ∧ inp.withinStatedScope = .established) ∧
    ((assessReportUseAndExemption.expected inp).lawfulUse = .negated ↔
      inp.isClientOrUser = .established ∧
      (inp.followsLaw = .negated ∨ inp.withinStatedScope = .negated)) ∧
    ((assessReportUseAndExemption.expected inp).appraiserExempt = .negated ↔
      inp.isClientOrUser = .established ∧
      inp.followsLaw = .established ∧ inp.withinStatedScope = .established) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hne
    cases hu : inp.isClientOrUser
    · exact absurd hu hne
    · simp [assessReportUseAndExemption, gated, hu]
    · simp [assessReportUseAndExemption, gated, hu]
  · cases hu : inp.isClientOrUser <;>
      simp [assessReportUseAndExemption, gated, hu, FactStatus.and_eq_established_iff]
  · cases hu : inp.isClientOrUser <;>
      simp [assessReportUseAndExemption, gated, hu, FactStatus.and_eq_negated_iff]
  · cases hu : inp.isClientOrUser <;>
      simp [assessReportUseAndExemption, gated, hu, FactStatus.not_eq_negated_iff,
        FactStatus.and_eq_established_iff]

end CnLaw.Semantics.Economic.AssetAppraisalAndAudit.AppraisalInstitutions
