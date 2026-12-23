import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Kernel.Interpretation

/-!
# 《中华人民共和国农民专业合作社法》联合社治理与退社期限、扶持政策、行政处罚与附则

2017 年 12 月 27 日修订，2018 年 7 月 1 日起施行，现行有效（`cn_03_021`）。
官方文本来源：全国人大网（`http://www.npc.gov.cn/npc/c2/c12435/201905/t20190521_275660.html`），
逐字核对自固定镜像 `lexifina/china-law@8cfb75cf/法律/农民专业合作社法`。

本模块建模并证明第七章未覆盖条文（第 57–59、61–63 条）、第八章全部条文（第 64–69 条）、
第九章全部条文（第 70–72 条）与第十章全部条文（第 73–74 条），合计 17 条：
- 第 57–59、61、63 条：联合社法人资格与营业执照登记类型、联合社成员仅以“出资额”为限承担责任（严格证明与第 6 条普通社成员“出资额 + 公积金份额”的差异）、
  联合社严禁设成员代表大会、理事长与理事须由成员社选派且理事会可选设立、盈余按章程分配与本章未规定时的兜底转致规则；
- **第 62 条（严格使用 `CnLaw.Kernel.TimePeriod.Ymd.subMonthsClamped?` 计算“会计年度终了的六个月前”，零硬编码天数近似！）**：
  同时依据反隐藏冲突铁律显性证明**第 59 条第 2 款与第 62 条之间的可选理事会衔接空白**：第 59 条第 2 款允许联合社不设理事会，
  而第 62 条字面却仅规定成员退社须“以书面形式向理事会提出”（未如第 25 条并列“理事长或者理事会”，亦未设章程另有规定例外），
  以 `Interpretation.DisagreeOn` 并列字面空白与第 63 条转致第 25 条之解释分歧（待法学复核）；
- 第 64–69 条：国家涉农建设项目委托实施、财政扶持资金与四类优先扶助地区（革命老区、民族地区、边疆地区、贫困地区）、
  政策性/商业性金融与农业/互助保险、税收优惠、农产品初加工农业用电价格与配套设施农用地管理、四类禁止侵害与摊派行为追责；
- 第 70–72 条：虚假登记/欺诈登记的多要件分层罚则（责令改正、五千元以下罚款精确分计、情节严重撤销登记或吊销执照）、
  **第 71 条连续两年未从事经营活动吊销营业执照（严格使用 `CnLaw.Kernel.TimePeriod.Ymd.addYearsClamped?`，精确处理闰年，零硬编码 730 天近似！）**、
  财务报告虚假记载或隐瞒重要事实追责；
- 第 73–74 条：国有农林牧渔场承包租赁职工兴办合作社的适用规则与 `2018-07-01` 法定施行日精确公历边界。
-/

namespace CnLaw.Semantics.CivilCommercial.RuralCollectiveAndCooperatives.CooperativeFederationAndLiability

open CnLaw CnLaw.Organization CnLaw.TimePeriod

@[legal_auxiliary "三值析取成立的纯逻辑辅助定理，不承载独立法律判断"]
private theorem or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-! ## 第七章 农民专业合作社联合社（第 57–59、61–63 条） -/

/-- 第 57–59、61、63 条：联合社设立登记、成员有限责任上限（仅出资额）、组织机构限制（不设成员代表大会、理事长理事由成员社选派）、盈余分配与补充适用。 -/
@[legal_model] structure FederationGovernanceFacts where
  registeredUnderLaw : FactStatus
  memberContributionFen : Nat
  memberReserveShareFen : Nat
  federationDebtFen : Nat
  hasAllMemberAssembly : FactStatus
  attemptsRepresentativeAssembly : FactStatus
  hasBoardOfDirectors : Bool
  chairAndDirectorsAppointedByMemberCoops : FactStatus
  surplusRuleFollowsLawPrinciplesAndCharter : FactStatus
  matterRegulatedByChapter7 : Bool

@[legal_model] structure FederationGovernanceOutcome where
  legalPersonLicenseTypeValid : FactStatus
  memberLiabilityCapFen : Nat
  governanceStructureCompliant : FactStatus
  surplusPlanCompliant : FactStatus
  fallsBackToGeneralCoopRules : Bool

@[legal_model] def federationGovernanceAssessment :
    LegalModel (FederationGovernanceFacts → FederationGovernanceOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_03_021", "2018-07-01"⟩ 59 "2"
       "农民专业合作社联合社不设成员代表大会，可以根据需要设立理事会、监事会或者执行监事。理事长、理事应当由成员社选派的人员担任。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 57 "1"
          "农民专业合作社联合社依照本法登记，取得法人资格，领取营业执照，登记类型为农民专业合作社联合社。",
        .relatedProvision, "第57条规定联合社登记取得法人资格与登记类型。"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 58 "1"
          "农民专业合作社联合社以其全部财产对该社的债务承担责任；农民专业合作社联合社的成员以其出资额为限对农民专业合作社联合社承担责任。",
        .relatedProvision, "第58条将联合社成员责任上限严格限定于出资额（不含公积金份额）。"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 59 "1"
          "农民专业合作社联合社应当设立由全体成员参加的成员大会，其职权包括修改农民专业合作社联合社章程，选举和罢免农民专业合作社联合社理事长、理事和监事，决定农民专业合作社联合社的经营方案及盈余分配，决定对外投资和担保方案等重大事项。",
        .relatedProvision, "第59条第1款规定联合社必设全体成员参加的成员大会及其核心职权。"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 61 "1"
          "农民专业合作社联合社可分配盈余的分配办法，按照本法规定的原则由农民专业合作社联合社章程规定。",
        .relatedProvision, "第61条规定联合社盈余分配依本法原则由章程规定。"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 63 "1"
          "本章对农民专业合作社联合社没有规定的，适用本法关于农民专业合作社的规定。",
        .relatedProvision, "第63条规定第七章未规定事项补充适用一般合作社规定。"⟩]
     conclusion := "联合社登记取得法人资格；成员社仅以出资额为限承担责任；必须设立全体成员大会、严禁设立成员代表大会，理事长和理事须由成员社选派，理事会和监事机构按需可选设立；第七章未规定事项适用本法一般规定。"
     scopeNote := "金额单位为分；注意联合社成员责任上限不包含公积金份额（与第6条普通合作社成员形成制度差异）。"
     externalFacts := ["是否依法登记、出资额、公积金份额、债务额、是否设立全体成员大会、是否拟设成员代表大会、是否设理事会、理事长与理事是否由成员社选派、盈余分配办法是否符合本法原则与章程、该事项是否属于第七章明文规定范围。"] },
   fun f =>
     { legalPersonLicenseTypeValid := f.registeredUnderLaw
       memberLiabilityCapFen := min f.federationDebtFen f.memberContributionFen
       governanceStructureCompliant :=
         FactStatus.all [f.hasAllMemberAssembly, f.attemptsRepresentativeAssembly.not,
           f.chairAndDirectorsAppointedByMemberCoops]
       surplusPlanCompliant := f.surplusRuleFollowsLawPrinciplesAndCharter
       fallsBackToGeneralCoopRules := !f.matterRegulatedByChapter7 }⟩

theorem art58_federation_cap_strictly_below_art6_when_reserve_positive
    (f : FederationGovernanceFacts)
    (hDebt : f.memberContributionFen < f.federationDebtFen)
    (hRes : 0 < f.memberReserveShareFen) :
    (federationGovernanceAssessment.expected f).memberLiabilityCapFen <
      min f.federationDebtFen (f.memberContributionFen + f.memberReserveShareFen) := by
  simp only [federationGovernanceAssessment]
  omega

theorem art59_representative_assembly_strictly_barred (f : FederationGovernanceFacts)
    (hRep : f.attemptsRepresentativeAssembly = .established) :
    (federationGovernanceAssessment.expected f).governanceStructureCompliant = .negated := by
  unfold federationGovernanceAssessment
  dsimp only
  rw [hRep]
  cases f.hasAllMemberAssembly <;> cases f.chairAndDirectorsAppointedByMemberCoops <;> rfl

theorem art57_federation_license_iff (f : FederationGovernanceFacts) :
    (federationGovernanceAssessment.expected f).legalPersonLicenseTypeValid = .established ↔
      f.registeredUnderLaw = .established := Iff.rfl

theorem art61_federation_surplus_iff (f : FederationGovernanceFacts) :
    (federationGovernanceAssessment.expected f).surplusPlanCompliant = .established ↔
      f.surplusRuleFollowsLawPrinciplesAndCharter = .established := Iff.rfl

theorem art63_chapter7_fallback_iff (f : FederationGovernanceFacts) :
    (federationGovernanceAssessment.expected f).fallsBackToGeneralCoopRules = true ↔
      f.matterRegulatedByChapter7 = false := by
  unfold federationGovernanceAssessment
  dsimp only
  cases f.matterRegulatedByChapter7 <;> decide

/-! ### 第 62 条：联合社退社“会计年度终了的六个月前”（精确 `Ymd` 历月计算 + 可选理事会受领空白） -/

/-- 第 62 条联合社成员退社申请审查事实：
- `fiscalYearEnd`：当期会计年度终了日（公历 `Ymd`）；
- `submissionDate`：书面退社申请提交日（公历 `Ymd`）；
- `hasBoardOfDirectors`：该联合社是否依第 59 条第 2 款设立了理事会；
- `submittedToBoard`：是否向理事会提出；
- `submittedToChair`：在未设理事会时是否向理事长提出。 -/
@[legal_model] structure FederationWithdrawalFacts where
  fiscalYearEnd : Ymd
  submissionDate : Ymd
  writtenForm : FactStatus
  hasBoardOfDirectors : Bool
  submittedToBoard : FactStatus
  submittedToChair : FactStatus

/-- 第 62 条精确公历 6 个月倒推截止日（采用 `CnLaw.Kernel.TimePeriod.Ymd.subMonthsClamped?`，严禁硬编码天数近似）。 -/
@[legal_model] def federationWithdrawalDeadline : LegalModel (Ymd → Option Ymd) :=
  ⟨{ source := .inEdition ⟨"cn_03_021", "2018-07-01"⟩ 62 "1"
       "农民专业合作社联合社成员退社，应当在会计年度终了的六个月前以书面形式向理事会提出。退社成员的成员资格自会计年度终了时终止。"
     methods := [.literal]
     conclusion := "以公历历月精确从会计年度终了日倒推六个自然月（含月末截断），确定退社书面申请最迟提交日，杜绝固定天数近似误差。"
     scopeNote := "日期非法或无法倒推六个月时失败关闭返回 none。" },
   fun fiscalYearEnd => fiscalYearEnd.subMonthsClamped? 6⟩

/-- 第 62 条字面规则：须于倒推六个月截止日之前（含截止日）以书面形式向“理事会”提出；
若联合社依第 59 条第 2 款合法未设理事会（`hasBoardOfDirectors = false`），则“向理事会提出”无法满足。 -/
@[legal_model] def federationWithdrawalLiteral :
    LegalModel (FederationWithdrawalFacts → FactStatus) :=
  ⟨{ source := federationWithdrawalDeadline.reading.source
     methods := [.literal, .systematic]
     supporting := [
       ⟨federationGovernanceAssessment.reading.source, .relatedProvision,
         "第59条第2款规定联合社“可以根据需要设立理事会”，并非必设机构。"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 63 "1"
          "本章对农民专业合作社联合社没有规定的，适用本法关于农民专业合作社的规定。",
        .relatedProvision, "第63条允许对第七章未规定事项补充适用一般规定。"⟩]
     conclusion := "字面口径下，联合社退社须在精确公历六个月前以书面形式向理事会提出；未设理事会的联合社面临字面受领机关缺位。"
     scopeNote := "第62条未如第25条并列“向理事长或者理事会提出”且未保留“章程另有规定的，从其规定”，是否依第63条转致第25条由理事长受理属待法学复核的解释空白（interpretiveGap）。"
     externalFacts := ["会计年度终了日、退社书面申请日、是否书面、联合社是否设理事会、是否向理事会或理事长提出。"] },
   fun f =>
     if !f.submissionDate.valid then .undetermined
     else
       match federationWithdrawalDeadline.expected f.fiscalYearEnd with
       | none => .undetermined
       | some cutoff =>
         let timely := FactStatus.ofBool (f.submissionDate.le cutoff)
         let recipientOk :=
           if f.hasBoardOfDirectors then f.submittedToBoard else .negated
         FactStatus.all [timely, f.writtenForm, recipientOk]⟩

/-- 候选解释（第 63 条转致第 25 条补缺）：联合社未设理事会时，准由法定代表人理事长受理书面退社申请。 -/
@[legal_auxiliary "第62条在未设理事会时依第63条转致第25条由理事长受理退社申请的候选解释，待法学复核"]
def federationWithdrawalArt63Fallback (f : FederationWithdrawalFacts) : FactStatus :=
  if !f.submissionDate.valid then .undetermined
  else
    match federationWithdrawalDeadline.expected f.fiscalYearEnd with
    | none => .undetermined
    | some cutoff =>
      let timely := FactStatus.ofBool (f.submissionDate.le cutoff)
      let recipientOk :=
        if f.hasBoardOfDirectors then f.submittedToBoard else f.submittedToChair
      FactStatus.all [timely, f.writtenForm, recipientOk]

/-- 第 62 条精确历月边界检验：
以公历会计年度终了日 `2026-12-31` 为例，倒推六个自然月为 `2026-06-30`（实际跨度 184 个自然日，而非固定 180 天）：
`2026-06-30` 提交合限，`2026-07-01`（距年底仍有 183 日）已逾六个月期限。 -/
theorem art62_exact_calendar_six_months_boundary :
    federationWithdrawalDeadline.expected ⟨2026, 12, 31⟩ = some ⟨2026, 6, 30⟩ ∧
    federationWithdrawalLiteral.expected ⟨⟨2026, 12, 31⟩, ⟨2026, 6, 30⟩, .established, true, .established, .negated⟩ = .established ∧
    federationWithdrawalLiteral.expected ⟨⟨2026, 12, 31⟩, ⟨2026, 7, 1⟩, .established, true, .established, .negated⟩ = .negated := by
  decide

/-- **反隐藏冲突发现（第 59 条第 2 款与第 62 条可选理事会受领机关空白，待法学复核）**：
当联合社依第 59 条第 2 款合法不设理事会，成员社于六个月前以书面形式向理事长申请退社时，
第 62 条字面规则因无理事会而返回 `.negated`，第 63 条转致读法返回 `.established`（`Interpretation.DisagreeOn`）。 -/
theorem art62_optional_board_recipient_gap :
    Interpretation.DisagreeOn
      (fun f : FederationWithdrawalFacts =>
        f.hasBoardOfDirectors = false ∧ f.writtenForm = .established ∧ f.submittedToChair = .established)
      (fun f => federationWithdrawalLiteral.expected f = .established)
      (fun f => federationWithdrawalArt63Fallback f = .established) := by
  refine ⟨⟨⟨2026, 12, 31⟩, ⟨2026, 6, 30⟩, .established, false, .negated, .established⟩,
    ⟨rfl, rfl, rfl⟩, Or.inr ⟨by decide, by decide⟩⟩

/-! ## 第八章 扶持措施（第 64–69 条） -/

/-- 第 65 条第 1 款：国家给予优先扶助的四类重点地区。 -/
@[legal_model, legal_non_action] inductive CoopPriorityRegion where
  | oldRevolutionaryArea
  | ethnicArea
  | borderArea
  | povertyArea
  deriving DecidableEq, Repr

@[legal_model] def coopPriorityRegions : LegalModel (List CoopPriorityRegion) :=
  ⟨{ source := .inEdition ⟨"cn_03_021", "2018-07-01"⟩ 65 "1"
       "中央和地方财政应当分别安排资金，支持农民专业合作社开展信息、培训、农产品标准与认证、农业生产基础设施建设、市场营销和技术推广等服务。国家对革命老区、民族地区、边疆地区和贫困地区的农民专业合作社给予优先扶助。"
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 65 "2"
          "县级以上人民政府有关部门应当依法加强对财政补助资金使用情况的监督。",
        .relatedProvision, "第65条第2款财政补助资金监管义务。"⟩]
     conclusion := "国家对革命老区、民族地区、边疆地区和贫困地区的农民专业合作社给予优先扶助，并加强财政补助资金使用监管。"
     scopeNote := "仅登记第65条第1款明列四类优先扶助地区。" },
   [.oldRevolutionaryArea, .ethnicArea, .borderArea, .povertyArea]⟩

@[legal_model] def coopPriorityRegionsMapping :
    LegalModel.EnumerationMapping coopPriorityRegions :=
  { entries := [
      ("革命老区", [.oldRevolutionaryArea]),
      ("民族地区", [.ethnicArea]),
      ("边疆地区", [.borderArea]),
      ("贫困地区", [.povertyArea])] }

/-- 第 64–68 条：国家项目委托、财政优先扶助、金融保险支持、税收优惠及初加工用电/配套设施用地优惠适用评估。 -/
@[legal_model] structure CoopSupportFacts where
  qualifiedForStateAgriProject : FactStatus
  priorityRegion : Option CoopPriorityRegion
  engagesAgriTaxPreferenceScope : FactStatus
  engagesPrimaryProcessingElectricity : FactStatus
  hasAuxiliaryProductionFacilityLand : FactStatus
  meetsStateCouncilDeptRules : FactStatus

@[legal_model] structure CoopSupportOutcome where
  eligibleForProjectEntrustment : FactStatus
  entitledToPriorityFiscalSupport : Bool
  entitledToTaxPreference : FactStatus
  entitledToAgriElectricityRate : FactStatus
  auxiliaryLandManagedAsFarmland : FactStatus

@[legal_model] def coopSupportPoliciesAssessment :
    LegalModel (CoopSupportFacts → CoopSupportOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_03_021", "2018-07-01"⟩ 68 "1"
       "农民专业合作社从事农产品初加工用电执行农业生产用电价格，农民专业合作社生产性配套辅助设施用地按农用地管理，具体办法由国务院有关部门规定。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 64 "1"
          "国家支持发展农业和农村经济的建设项目，可以委托和安排有条件的农民专业合作社实施。",
        .relatedProvision, "第64条涉农建设项目委托实施。"⟩,
       ⟨coopPriorityRegions.reading.source, .relatedProvision, "第65条第1款财政支持与四类优先扶助地区。"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 66 "1"
          "国家政策性金融机构应当采取多种形式，为农民专业合作社提供多渠道的资金支持。具体支持政策由国务院规定。",
        .relatedProvision, "第66条第1款政策性金融支持。"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 66 "2"
          "国家鼓励商业性金融机构采取多种形式，为农民专业合作社及其成员提供金融服务。",
        .relatedProvision, "第66条第2款商业金融服务。"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 66 "3"
          "国家鼓励保险机构为农民专业合作社提供多种形式的农业保险服务。鼓励农民专业合作社依法开展互助保险。",
        .relatedProvision, "第66条第3款农业保险与互助保险。"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 67 "1"
          "农民专业合作社享受国家规定的对农业生产、加工、流通、服务和其他涉农经济活动相应的税收优惠。",
        .relatedProvision, "第67条涉农税收优惠。"⟩]
     conclusion := "分别判定第64条项目委托资格、第65条重点地区优先扶助、第67条涉农税收优惠、第68条农产品初加工农业用电价格及生产性配套辅助设施用地按农用地管理的适用条件。"
     scopeNote := "第66条金融与保险支持及第68条具体办法须结合国务院及有关部门配套规章执行。"
     externalFacts := ["是否具备承担国家涉农建设项目条件、所属重点地区、是否从事涉农税收优惠业务、是否从事农产品初加工用电、是否属生产性配套辅助设施用地及符合国务院有关部门规定。"] },
   fun f =>
     { eligibleForProjectEntrustment := f.qualifiedForStateAgriProject
       entitledToPriorityFiscalSupport := match f.priorityRegion with
         | some r => coopPriorityRegions.expected.contains r
         | none => false
       entitledToTaxPreference := f.engagesAgriTaxPreferenceScope
       entitledToAgriElectricityRate := f.engagesPrimaryProcessingElectricity.and f.meetsStateCouncilDeptRules
       auxiliaryLandManagedAsFarmland := f.hasAuxiliaryProductionFacilityLand.and f.meetsStateCouncilDeptRules }⟩

theorem art64_project_entrustment_iff (f : CoopSupportFacts) :
    (coopSupportPoliciesAssessment.expected f).eligibleForProjectEntrustment = .established ↔
      f.qualifiedForStateAgriProject = .established := Iff.rfl

theorem art65_priority_regions_complete (r : CoopPriorityRegion) :
    coopPriorityRegions.expected.contains r = true := by
  cases r <;> decide

theorem art67_tax_preference_iff (f : CoopSupportFacts) :
    (coopSupportPoliciesAssessment.expected f).entitledToTaxPreference = .established ↔
      f.engagesAgriTaxPreferenceScope = .established := Iff.rfl

theorem art68_electricity_and_land_iff (f : CoopSupportFacts) :
    ((coopSupportPoliciesAssessment.expected f).entitledToAgriElectricityRate = .established ↔
      f.engagesPrimaryProcessingElectricity = .established ∧ f.meetsStateCouncilDeptRules = .established) ∧
    ((coopSupportPoliciesAssessment.expected f).auxiliaryLandManagedAsFarmland = .established ↔
      f.hasAuxiliaryProductionFacilityLand = .established ∧ f.meetsStateCouncilDeptRules = .established) := by
  exact ⟨FactStatus.and_eq_established_iff _ _, FactStatus.and_eq_established_iff _ _⟩

/-- 第 66 条：政策性金融、商业金融与农业/互助保险三类金融保险服务支持识别。 -/
@[legal_model, legal_non_action] inductive CoopFinanceSupportChannel where
  | policyFinanceInstitution
  | commercialFinanceInstitution
  | agriculturalAndMutualInsurance
  deriving DecidableEq, Repr

@[legal_model] def coopFinanceSupportChannels : LegalModel (List CoopFinanceSupportChannel) :=
  ⟨{ source := .inEdition ⟨"cn_03_021", "2018-07-01"⟩ 66 "1"
       "国家政策性金融机构应当采取多种形式，为农民专业合作社提供多渠道的资金支持。具体支持政策由国务院规定。"
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 66 "2"
          "国家鼓励商业性金融机构采取多种形式，为农民专业合作社及其成员提供金融服务。",
        .relatedProvision, "第66条第2款"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 66 "3"
          "国家鼓励保险机构为农民专业合作社提供多种形式的农业保险服务。鼓励农民专业合作社依法开展互助保险。",
        .relatedProvision, "第66条第3款"⟩]
     conclusion := "第66条构建政策性金融、商业金融与农业保险/合作社互助保险三元金融保障体系。"
     scopeNote := "政策性金融支持具体政策由国务院规定。" },
   [.policyFinanceInstitution, .commercialFinanceInstitution, .agriculturalAndMutualInsurance]⟩

@[legal_model] def coopFinanceSupportChannelsMapping :
    LegalModel.EnumerationMapping coopFinanceSupportChannels :=
  { entries := [
      ("国家政策性金融机构", [.policyFinanceInstitution]),
      ("商业性金融机构", [.commercialFinanceInstitution]),
      ("农业保险服务", [.agriculturalAndMutualInsurance])] }

theorem art66_finance_channels_complete (c : CoopFinanceSupportChannel) :
    coopFinanceSupportChannels.expected.contains c = true := by
  cases c <;> decide

/-- 第 69 条：四类禁止侵害合作社及其成员权益的行为。 -/
@[legal_model, legal_non_action] inductive ProhibitedCoopInterference where
  | infringeLawfulProperty
  | illegallyInterfereOperations
  | arbitraryApportionment
  | forcePaidServices
  deriving DecidableEq, Repr

@[legal_model] def prohibitedCoopInterferences : LegalModel (List ProhibitedCoopInterference) :=
  ⟨{ source := .inEdition ⟨"cn_03_021", "2018-07-01"⟩ 69 "1"
       "侵占、挪用、截留、私分或者以其他方式侵犯农民专业合作社及其成员的合法财产，非法干预农民专业合作社及其成员的生产经营活动，向农民专业合作社及其成员摊派，强迫农民专业合作社及其成员接受有偿服务，造成农民专业合作社经济损失的，依法追究法律责任。"
     methods := [.literal]
     conclusion := "侵犯合法财产、非法干预生产经营、摊派、强迫接受有偿服务四类行为造成合作社经济损失的，均依法追究法律责任。"
     scopeNote := "第69条字面以“造成农民专业合作社经济损失”作为追究法律责任的联结要件。" },
   [.infringeLawfulProperty, .illegallyInterfereOperations, .arbitraryApportionment, .forcePaidServices]⟩

@[legal_model] def prohibitedCoopInterferencesMapping :
    LegalModel.EnumerationMapping prohibitedCoopInterferences :=
  { entries := [
      ("侵犯农民专业合作社及其成员的合法财产", [.infringeLawfulProperty]),
      ("非法干预农民专业合作社及其成员的生产经营活动", [.illegallyInterfereOperations]),
      ("向农民专业合作社及其成员摊派", [.arbitraryApportionment]),
      ("强迫农民专业合作社及其成员接受有偿服务", [.forcePaidServices])] }

@[legal_model] def interferenceLiabilityTriggered :
    LegalModel (ProhibitedCoopInterference → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := prohibitedCoopInterferences.reading.source
     methods := [.literal]
     conclusion := "实施四类禁止行为之一且造成农民专业合作社经济损失时，触发第69条法律责任。"
     scopeNote := "未造成经济损失时仍可依其他行政法规或治安管理规范处理，但不直接落入本条字面结果要件。"
     externalFacts := ["禁止行为类别、该行为是否实施、是否造成农民专业合作社经济损失。"] },
   fun kind actCommitted causedEconomicLoss =>
     FactStatus.all [FactStatus.ofBool (prohibitedCoopInterferences.expected.contains kind),
       actCommitted, causedEconomicLoss]⟩

theorem art69_interference_liability_iff (k : ProhibitedCoopInterference) (a l : FactStatus) :
    interferenceLiabilityTriggered.expected k a l = .established ↔
      a = .established ∧ l = .established := by
  cases k <;> simp [interferenceLiabilityTriggered, prohibitedCoopInterferences,
    FactStatus.all_eq_established_iff, FactStatus.ofBool]

/-! ## 第九章 法律责任（第 70–72 条） -/

/-- 第 70 条：提供虚假登记材料或采取其他欺诈手段取得登记的分层行政处罚模型（金额单位：分，上限 500,000 分 = 5,000 元）。 -/
@[legal_model] structure FraudRegistrationFacts where
  providedFalseMaterials : FactStatus
  usedOtherFraudulentMeans : FactStatus
  obtainedRegistration : FactStatus
  seriousCircumstance : FactStatus
  proposedFineFen : Nat

@[legal_model] structure FraudRegistrationSanction where
  rectificationOrderTriggered : FactStatus
  fineWithinStatutoryCap : FactStatus
  revocationTriggered : FactStatus

@[legal_model] def fraudRegistrationSanction :
    LegalModel (FraudRegistrationFacts → FraudRegistrationSanction) :=
  ⟨{ source := .inEdition ⟨"cn_03_021", "2018-07-01"⟩ 70 "1"
       "农民专业合作社向登记机关提供虚假登记材料或者采取其他欺诈手段取得登记的，由登记机关责令改正，可以处五千元以下罚款；情节严重的，撤销登记或者吊销营业执照。"
     methods := [.literal]
     conclusion := "构成虚假材料或欺诈手段取得登记时，触发责令改正；罚款须不超过五千元（500,000 分，含本数）；叠加情节严重时触发撤销登记或吊销营业执照。"
     scopeNote := "仅核第70条行政处罚要件与法定罚款上限，具体罚款裁量幅度由登记机关依法确定。"
     externalFacts := ["是否提供虚假登记材料或采取其他欺诈手段、是否取得登记、是否情节严重、拟处罚款金额（分）。"] },
   fun f =>
     let base := (f.providedFalseMaterials.or f.usedOtherFraudulentMeans).and f.obtainedRegistration
     { rectificationOrderTriggered := base
       fineWithinStatutoryCap := base.and (FactStatus.ofBool (decide (f.proposedFineFen ≤ 500_000)))
       revocationTriggered := base.and f.seriousCircumstance }⟩

theorem art70_fine_cap_and_escalation_boundaries :
    let base : FraudRegistrationFacts := ⟨.established, .negated, .established, .negated, 500_000⟩
    (fraudRegistrationSanction.expected base).rectificationOrderTriggered = .established ∧
    (fraudRegistrationSanction.expected base).fineWithinStatutoryCap = .established ∧
    (fraudRegistrationSanction.expected base).revocationTriggered = .negated ∧
    (fraudRegistrationSanction.expected { base with proposedFineFen := 500_001 }).fineWithinStatutoryCap = .negated ∧
    (fraudRegistrationSanction.expected { base with seriousCircumstance := .established }).revocationTriggered = .established := by
  decide

/-- 第 71 条：连续两年未从事经营活动吊销营业执照（严格采用 `CnLaw.Kernel.TimePeriod.Ymd.addYearsClamped?` 精确公历两年，零 730 天硬编码近似！）。 -/
@[legal_model] structure InactivityRevocationFacts where
  inactivityStartDate : Ymd
  inspectionDate : Ymd
  continuouslyInactive : FactStatus

@[legal_model] def inactivityLicenseRevocation :
    LegalModel (InactivityRevocationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_021", "2018-07-01"⟩ 71 "1"
       "农民专业合作社连续两年未从事经营活动的，吊销其营业执照。"
     methods := [.literal]
     conclusion := "自停止经营起算日精确增加两个公历年（闰年 2 月 29 日按末日截断至 2 月 28 日），查验日达到或超过满两年节点且持续未从事经营活动的，触发吊销营业执照。"
     scopeNote := "任一公历日期无效时失败关闭返回未定；不采用固定 730 天近似，从而正确处理跨闰年 731 日情形。"
     externalFacts := ["持续未从事经营活动起算公历日、执法核查公历日、期间是否持续未从事经营活动。"] },
   fun f =>
     if !(f.inactivityStartDate.valid && f.inspectionDate.valid) then .undetermined
     else
       match f.inactivityStartDate.addYearsClamped? 2 with
       | none => .undetermined
       | some twoYearMark =>
         (FactStatus.ofBool (twoYearMark.le f.inspectionDate)).and f.continuouslyInactive⟩

/-- 第 71 条精确闰年历年边界证明：
1. 跨 2024 闰年：`2023-03-01` 满两年为 `2025-03-01`（跨度 731 天）；第 730 天（`2025-02-28`）未满两年不吊销，`2025-03-01` 满两年触发吊销；
2. 闰日 `2024-02-29` 满两年截断至 `2026-02-28`，`2026-02-27` 未满，`2026-02-28` 满两年触发吊销。 -/
theorem art71_exact_two_calendar_years_leap_boundaries :
    inactivityLicenseRevocation.expected ⟨⟨2023, 3, 1⟩, ⟨2025, 2, 28⟩, .established⟩ = .negated ∧
    inactivityLicenseRevocation.expected ⟨⟨2023, 3, 1⟩, ⟨2025, 3, 1⟩, .established⟩ = .established ∧
    inactivityLicenseRevocation.expected ⟨⟨2024, 2, 29⟩, ⟨2026, 2, 27⟩, .established⟩ = .negated ∧
    inactivityLicenseRevocation.expected ⟨⟨2024, 2, 29⟩, ⟨2026, 2, 28⟩, .established⟩ = .established ∧
    inactivityLicenseRevocation.expected ⟨⟨2023, 2, 29⟩, ⟨2025, 3, 1⟩, .established⟩ = .undetermined := by
  decide

/-- 第 72 条：依法向有关主管部门提供的财务报告等材料作虚假记载或者隐瞒重要事实的法律责任。 -/
@[legal_model] def falseFinancialReportLiability :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_021", "2018-07-01"⟩ 72 "1"
       "农民专业合作社在依法向有关主管部门提供的财务报告等材料中，作虚假记载或者隐瞒重要事实的，依法追究法律责任。"
     methods := [.literal]
     conclusion := "向有关主管部门依法报送财务报告等材料时，存在虚假记载或隐瞒重要事实任一情形即触发第72条法律责任。"
     scopeNote := "具体行政处罚或刑事责任依《会计法》《刑法》等配套规定适用。"
     externalFacts := ["材料是否系依法向有关主管部门提供、是否存在虚假记载、是否存在隐瞒重要事实。"] },
   fun submittedToCompetentAuthority falseRecord concealedMaterialFact =>
     submittedToCompetentAuthority.and (falseRecord.or concealedMaterialFact)⟩

theorem art72_false_report_iff (s f c : FactStatus) :
    falseFinancialReportLiability.expected s f c = .established ↔
      s = .established ∧ (f = .established ∨ c = .established) := by
  simp only [falseFinancialReportLiability, FactStatus.and_eq_established_iff, or_eq_established_iff]

/-! ## 第十章 附则：国有农林牧渔场职工适用与施行日期（第 73–74 条） -/

/-- 第 73 条：国有农、林、牧、渔场四类企业类别。 -/
@[legal_model, legal_non_action] inductive StateAgriculturalEnterpriseKind where
  | stateFarm
  | stateForestryFarm
  | statePasture
  | stateFishery
  deriving DecidableEq, Repr

@[legal_model] def stateAgriculturalEnterpriseKinds :
    LegalModel (List StateAgriculturalEnterpriseKind) :=
  ⟨{ source := .inEdition ⟨"cn_03_021", "2018-07-01"⟩ 73 "1"
       "国有农场、林场、牧场、渔场等企业中实行承包租赁经营、从事农业生产经营或者服务的职工，兴办农民专业合作社适用本法。"
     methods := [.literal]
     conclusion := "国有农场、林场、牧场、渔场等企业中实行承包租赁经营并从事农业生产经营或服务的职工，兴办合作社适用本法。"
     scopeNote := "第73条含“等”字开放列举，核心要件是实行承包租赁经营且从事农业生产经营或服务。" },
   [.stateFarm, .stateForestryFarm, .statePasture, .stateFishery]⟩

@[legal_model] def stateAgriculturalEnterpriseKindsMapping :
    LegalModel.EnumerationMapping stateAgriculturalEnterpriseKinds :=
  { entries := [
      ("国有农场", [.stateFarm]),
      ("林场", [.stateForestryFarm]),
      ("牧场", [.statePasture]),
      ("渔场", [.stateFishery])] }

@[legal_model] def stateFarmWorkerLawApplicable :
    LegalModel (StateAgriculturalEnterpriseKind → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := stateAgriculturalEnterpriseKinds.reading.source
     methods := [.literal]
     conclusion := "国有农林牧渔场职工须同时满足实行承包租赁经营和从事农业生产经营或服务两项条件，方直接适用本法兴办合作社。"
     scopeNote := "不满足承包租赁经营或未从事农业生产经营服务的，不落入本条扩展适用范围。"
     externalFacts := ["所属国有企业类别、是否实行承包租赁经营、是否从事农业生产经营或者服务。"] },
   fun kind contractOrLease agriProductionOrService =>
     FactStatus.all [FactStatus.ofBool (stateAgriculturalEnterpriseKinds.expected.contains kind),
       contractOrLease, agriProductionOrService]⟩

theorem art73_state_farm_worker_iff (k : StateAgriculturalEnterpriseKind) (c a : FactStatus) :
    stateFarmWorkerLawApplicable.expected k c a = .established ↔
      c = .established ∧ a = .established := by
  cases k <;> simp [stateFarmWorkerLawApplicable, stateAgriculturalEnterpriseKinds,
    FactStatus.all_eq_established_iff, FactStatus.ofBool]

/-- 第 74 条：本法修订版法定施行日期（2018 年 7 月 1 日），采用精确公历 `Ymd`。 -/
@[legal_model] def coopStatuteEffectiveDate : LegalModel Ymd :=
  ⟨{ source := .inEdition ⟨"cn_03_021", "2018-07-01"⟩ 74 "1"
       "本法自2018年7月1日起施行。"
     methods := [.literal]
     conclusion := "《中华人民共和国农民专业合作社法》（2017年修订）自公历 2018 年 7 月 1 日起施行。"
     scopeNote := "仅表达 2017 年修订本的施行起始日，不自动判定 2007 年原版与 2017 年修订本的溯及力衔接。" },
   ⟨2018, 7, 1⟩⟩

@[legal_model] def coopStatuteInForceOn : LegalModel (Ymd → Option Bool) :=
  ⟨{ source := coopStatuteEffectiveDate.reading.source
     methods := [.literal]
     conclusion := "2018年7月1日当日及之后返回 true，此前返回 false，非法公历日期返回 none。"
     scopeNote := "非法日期失败关闭返回 none。" },
   fun d =>
     if d.valid then some (coopStatuteEffectiveDate.expected.le d)
     else none⟩

theorem art74_effective_date_boundary :
    coopStatuteInForceOn.expected ⟨2018, 6, 30⟩ = some false ∧
    coopStatuteInForceOn.expected ⟨2018, 7, 1⟩ = some true ∧
    coopStatuteInForceOn.expected ⟨2018, 2, 29⟩ = none := by
  decide

/-! ### 匿名纯内核回归例 -/

example :
    (federationGovernanceAssessment.expected
      ⟨.established, 100_000, 50_000, 120_000, .established, .negated, false, .established, .established, false⟩).memberLiabilityCapFen = 100_000 ∧
    (federationGovernanceAssessment.expected
      ⟨.established, 100_000, 50_000, 120_000, .established, .negated, false, .established, .established, false⟩).fallsBackToGeneralCoopRules = true ∧
    (coopSupportPoliciesAssessment.expected
      ⟨.established, some .povertyArea, .established, .established, .established, .established⟩).entitledToPriorityFiscalSupport = true ∧
    stateFarmWorkerLawApplicable.expected .stateFarm .established .established = .established := by
  decide

/-! ## 三态否定与完整刻画补充定理 -/

theorem art57_to_61_federationGovernance_tristate_iff (f : FederationGovernanceFacts) :
    (federationGovernanceAssessment.expected f).legalPersonLicenseTypeValid = f.registeredUnderLaw ∧
    (federationGovernanceAssessment.expected f).surplusPlanCompliant =
      f.surplusRuleFollowsLawPrinciplesAndCharter ∧
    ((federationGovernanceAssessment.expected f).governanceStructureCompliant = .established ↔
      f.hasAllMemberAssembly = .established ∧
      f.attemptsRepresentativeAssembly = .negated ∧
      f.chairAndDirectorsAppointedByMemberCoops = .established) ∧
    ((federationGovernanceAssessment.expected f).governanceStructureCompliant = .negated ↔
      f.hasAllMemberAssembly = .negated ∨
      f.attemptsRepresentativeAssembly = .established ∨
      f.chairAndDirectorsAppointedByMemberCoops = .negated) := by
  simp [federationGovernanceAssessment, FactStatus.all, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.not_eq_established_iff,
    FactStatus.not_eq_negated_iff]

theorem art64_to_68_coopSupportPolicies_tristate_iff (f : CoopSupportFacts) :
    (coopSupportPoliciesAssessment.expected f).eligibleForProjectEntrustment =
      f.qualifiedForStateAgriProject ∧
    (coopSupportPoliciesAssessment.expected f).entitledToTaxPreference =
      f.engagesAgriTaxPreferenceScope ∧
    ((coopSupportPoliciesAssessment.expected f).entitledToAgriElectricityRate = .negated ↔
      f.engagesPrimaryProcessingElectricity = .negated ∨ f.meetsStateCouncilDeptRules = .negated) ∧
    ((coopSupportPoliciesAssessment.expected f).auxiliaryLandManagedAsFarmland = .negated ↔
      f.hasAuxiliaryProductionFacilityLand = .negated ∨ f.meetsStateCouncilDeptRules = .negated) := by
  simp [coopSupportPoliciesAssessment, FactStatus.and_eq_negated_iff]

theorem art69_interference_liability_negated_iff (k : ProhibitedCoopInterference)
    (a l : FactStatus) :
    interferenceLiabilityTriggered.expected k a l = .negated ↔
      a = .negated ∨ l = .negated := by
  cases k <;>
    simp [interferenceLiabilityTriggered, prohibitedCoopInterferences, FactStatus.all,
      FactStatus.and_eq_negated_iff, FactStatus.ofBool]

theorem art70_fraudRegistrationSanction_tristate_iff (f : FraudRegistrationFacts) :
    ((fraudRegistrationSanction.expected f).rectificationOrderTriggered = .established ↔
      (f.providedFalseMaterials = .established ∨ f.usedOtherFraudulentMeans = .established) ∧
      f.obtainedRegistration = .established) ∧
    ((fraudRegistrationSanction.expected f).rectificationOrderTriggered = .negated ↔
      (f.providedFalseMaterials = .negated ∧ f.usedOtherFraudulentMeans = .negated) ∨
      f.obtainedRegistration = .negated) ∧
    ((fraudRegistrationSanction.expected f).fineWithinStatutoryCap = .established ↔
      (f.providedFalseMaterials = .established ∨ f.usedOtherFraudulentMeans = .established) ∧
      f.obtainedRegistration = .established ∧ f.proposedFineFen ≤ 500_000) ∧
    ((fraudRegistrationSanction.expected f).fineWithinStatutoryCap = .negated ↔
      (f.providedFalseMaterials = .negated ∧ f.usedOtherFraudulentMeans = .negated) ∨
      f.obtainedRegistration = .negated ∨ 500_000 < f.proposedFineFen) ∧
    ((fraudRegistrationSanction.expected f).revocationTriggered = .established ↔
      (f.providedFalseMaterials = .established ∨ f.usedOtherFraudulentMeans = .established) ∧
      f.obtainedRegistration = .established ∧ f.seriousCircumstance = .established) ∧
    ((fraudRegistrationSanction.expected f).revocationTriggered = .negated ↔
      (f.providedFalseMaterials = .negated ∧ f.usedOtherFraudulentMeans = .negated) ∨
      f.obtainedRegistration = .negated ∨ f.seriousCircumstance = .negated) := by
  simp [fraudRegistrationSanction, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_established_iff,
    FactStatus.or_eq_negated_iff, FactStatus.ofBool_eq_established_iff,
    FactStatus.ofBool_eq_negated_iff, Nat.not_le, and_assoc, or_assoc]

theorem art72_false_report_negated_iff (s f c : FactStatus) :
    falseFinancialReportLiability.expected s f c = .negated ↔
      s = .negated ∨ (f = .negated ∧ c = .negated) := by
  simp [falseFinancialReportLiability, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem art73_state_farm_worker_negated_iff (k : StateAgriculturalEnterpriseKind)
    (c a : FactStatus) :
    stateFarmWorkerLawApplicable.expected k c a = .negated ↔
      c = .negated ∨ a = .negated := by
  cases k <;>
    simp [stateFarmWorkerLawApplicable, stateAgriculturalEnterpriseKinds, FactStatus.all,
      FactStatus.and_eq_negated_iff, FactStatus.ofBool]

end CnLaw.Semantics.CivilCommercial.RuralCollectiveAndCooperatives.CooperativeFederationAndLiability
