import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 计量器具的强制检定、使用禁止与争议数据依据
《中华人民共和国计量法》2018-10-26 第五次修正，2018-10-26 施行。
https://www.samr.gov.cn/zfjcj/tzgg/art/2023/art_5fde74a478f44491a30b1fefcca087d7.html
-/

namespace CnLaw.Semantics.Economic.Metrology.VerificationEvidence
open CnLaw CnLaw.Organization

@[legal_auxiliary "展开证明中的三值析取，不附加事实推定"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "展开证明中的三值合取，不将未定当作否定"]
private theorem both (a b : FactStatus) :
    a.and b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定只把明确否定转成肯定"]
private theorem denied (a : FactStatus) :
    a.not = .established ↔ a = .negated := by cases a <;> decide

/-- 工作计量器具的四类实际用途与是否列入适用强检目录分别核实。 -/
@[legal_model] structure WorkingUse where
  trade : FactStatus
  safety : FactStatus
  health : FactStatus
  environment : FactStatus
  listedForVerification : FactStatus

@[legal_source] def compulsoryText : LawSource.SourceText :=
  ⟨⟨.registered "cn_05_005", "2018-10-26", 9, "1"⟩,
        "县级以上人民政府计量行政部门对社会公用计量标准器具，部门和企业、事业单位使用的最高计量标准器具，以及用于贸易结算、安全防护、医疗卫生、环境监测方面的列入强制检定目录的工作计量器具，实行强制检定。未按照规定申请检定或者检定不合格的，不得使用。实行强制检定的工作计量器具的目录和管理办法，由国务院制定。"⟩

@[legal_model] def working : LegalModel (WorkingUse → FactStatus) :=
  ⟨{ source := compulsoryText
     methods := [.literal]
     conclusion := "工作计量器具至少满足一类法定用途，还须落入强制检定目录的强检范围。"
     scopeNote := "只查工作计量器具，目录中仅需型式批准不算列入强检。"
     externalFacts := ["实际用于贸易结算、安全防护、医疗卫生、环境监测各项事实，时点及规格所对应的目录强检范围。"] },
   fun u => u.listedForVerification.and (u.trade.or (u.safety.or (u.health.or u.environment)))⟩

theorem working_iff (u : WorkingUse) :
    working.expected u = .established ↔
      u.listedForVerification = .established ∧
      (u.trade = .established ∨ u.safety = .established ∨
       u.health = .established ∨ u.environment = .established) := by
  simp only [working, both, either]

theorem listing_alone (listed : FactStatus) :
    working.expected ⟨.negated, .negated, .negated, .negated, listed⟩ = .negated := by
  cases listed <;> rfl

theorem monitoring_needs_listing (listed : FactStatus) :
    working.expected ⟨.undetermined, .negated, .negated, .established, listed⟩ = listed := by
  cases listed <;> rfl

@[legal_model] def standard : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := compulsoryText
     methods := [.literal]
     conclusion := "社会公用计量标准器具与部门、企业、事业单位使用的最高计量标准器具均须强检。"
     scopeNote := "仅计量标准器具，不附加工作器具的用途或目录条件。"
     externalFacts := ["社会公用性质、是否为本款所列部门或单位使用的最高计量标准器具。"] },
   fun publicUse highest => publicUse.or highest⟩

theorem standard_iff (p h : FactStatus) :
    standard.expected p h = .established ↔ p = .established ∨ h = .established :=
  either p h

theorem unit_highest_only :
    standard.expected .negated .established = .established ∧
    standard.expected .negated .negated = .negated := by decide

@[legal_model] def useBar : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := compulsoryText
     methods := [.literal]
     conclusion := "强检范围内，未按规定申请或者检定不合格，任一成立即触发本款使用禁止。"
     scopeNote := "首参取标准器具或工作器具的强检判断，仅核本款两个事由，不由未触发推出允许使用。"
     externalFacts := ["强检属性、是否已按规定申请、是否有检定不合格事实。尚无结果不推定不合格。"] },
   fun mandatory applied failed => mandatory.and (applied.not.or failed)⟩

theorem bar_iff (m a f : FactStatus) :
    useBar.expected m a f = .established ↔
      m = .established ∧ (a = .negated ∨ f = .established) := by
  simp only [useBar, both, either, denied]

theorem filing_does_not_cure_failure (a : FactStatus) :
    useBar.expected .established a .established = .established ∧
    useBar.expected .established .established .undetermined = .undetermined := by
  cases a <;> decide

theorem working_bar_iff (u : WorkingUse) (a f : FactStatus) :
    useBar.expected (working.expected u) a f = .established ↔
      (u.listedForVerification = .established ∧
       (u.trade = .established ∨ u.safety = .established ∨
        u.health = .established ∨ u.environment = .established)) ∧
      (a = .negated ∨ f = .established) := by
  rw [bar_iff, working_iff]

/-- 分开表示第2款适用范围和是否走明列检定路径。 -/
@[legal_model] structure OtherVerification where
  inScope : FactStatus
  onListedRoute : FactStatus

@[legal_model] def other :
    LegalModel (FactStatus → FactStatus → FactStatus → OtherVerification) :=
  ⟨{ source := ⟨⟨.registered "cn_05_005", "2018-10-26", 9, "2"⟩,
        "对前款规定以外的其他计量标准器具和工作计量器具，使用单位应当自行定期检定或者送其他计量检定机构检定。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨compulsoryText, .relatedProvision, "从两类器具中扣除第1款强制检定范围。"⟩]
     conclusion := "其他标准或工作器具转入第2款。分别核对自行定期检定和送其他计量检定机构检定。"
     scopeNote := "仅识别本款明文路径。目录公告另涉非强检工作器具校准，不以未走明列路径作违法判断。"
     externalFacts := ["对应器具的强检判断、是否自行定期检定及是否送其他计量检定机构检定。"] },
   fun mandatory selfPeriodic sent =>
     ⟨mandatory.not, mandatory.not.and (selfPeriodic.or sent)⟩⟩

theorem other_route_iff (m p s : FactStatus) :
    (other.expected m p s).onListedRoute = .established ↔
      m = .negated ∧ (p = .established ∨ s = .established) := by
  simp only [other, both, denied, either]

theorem neither_verification_route :
    (other.expected .negated .negated .negated).inScope = .established ∧
    (other.expected .negated .negated .negated).onListedRoute = .negated := by decide

theorem unknown_scope_preserved (p s : FactStatus) :
    (other.expected .undetermined p s).inScope = .undetermined ∧
    (other.expected .undetermined p s).onListedRoute ≠ .established := by
  cases p <;> cases s <;> decide

@[legal_source] def systemText : LawSource.SourceText :=
  ⟨⟨.registered "cn_05_005", "2018-10-26", 10, "1"⟩,
        "计量检定必须按照国家计量检定系统表进行。国家计量检定系统表由国务院计量行政部门制定。"⟩

@[legal_model] def procedure : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_005", "2018-10-26", 10, "2"⟩,
        "计量检定必须执行计量检定规程。国家计量检定规程由国务院计量行政部门制定。没有国家计量检定规程的，由国务院有关主管部门和省、自治区、直辖市人民政府计量行政部门分别制定部门计量检定规程和地方计量检定规程。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨systemText, .relatedProvision, "国家计量检定系统表与计量检定规程并列要求。"⟩]
     conclusion := "检定须同时按国家系统表进行并执行适用规程，缺国家规程不免除规程要求。"
     scopeNote := "只核检定行为。国家规程缺位时，部门规程与地方规程的制定权限和具体适用另核。"
     externalFacts := ["是否按照国家计量检定系统表、是否执行依法适用的计量检定规程。"] },
   fun chart protocol => chart.and protocol⟩

theorem procedure_iff (c p : FactStatus) :
    procedure.expected c p = .established ↔ c = .established ∧ p = .established :=
  both c p

theorem chart_alone (p : FactStatus) :
    procedure.expected .established p = p := by cases p <;> rfl

@[legal_source] def institutionText : LawSource.SourceText :=
  ⟨⟨.registered "cn_05_005", "2018-10-26", 20, "1"⟩,
        "县级以上人民政府计量行政部门可以根据需要设置计量检定机构，或者授权其他单位的计量检定机构，执行强制检定和其他检定、测试任务。"⟩

@[legal_model] def task :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_005", "2018-10-26", 20, "2"⟩,
        "执行前款规定的检定、测试任务的人员，必须经考核合格。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨institutionText, .relatedProvision, "两类机构承担本条检定或测试任务的法定路径。"⟩]
     conclusion := "机构由有权部门设置或属其授权的其他单位的计量检定机构，执行任务人员另须考核合格。"
     scopeNote := "仅合查第20条所涉同一任务、机构与执行人员，不推定部门必须设置或授权。"
     externalFacts := ["县级以上人民政府计量行政部门按需设置或授权及任务范围、该执行人员考核结果。"] },
   fun establishedForTask authorizedForTask personPassed =>
     (establishedForTask.or authorizedForTask).and personPassed⟩

theorem task_iff (s a p : FactStatus) :
    task.expected s a p = .established ↔
      (s = .established ∨ a = .established) ∧ p = .established := by
  simp only [task, both, either]

theorem authorization_does_not_qualify_person (s p : FactStatus) :
    task.expected s .established p = p := by cases s <;> cases p <;> rfl

@[legal_model] def dispute :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_005", "2018-10-26", 21, "1"⟩,
        "处理因计量器具准确度所引起的纠纷，以国家计量基准器具或者社会公用计量标准器具检定的数据为准。"⟩
     methods := [.literal]
     conclusion := "因器具准确度引起的纠纷，国家计量基准器具或社会公用计量标准器具检定的数据为准。"
     scopeNote := "只识别本条争议和数据来源，不判断数据真实性、仲裁检定程序或其他证据效力。"
     externalFacts := ["纠纷成因、该数据是否分别源于两类器具的检定。"] },
   fun accuracy nationalReference publicStandard =>
     accuracy.and (nationalReference.or publicStandard)⟩

theorem dispute_iff (a n p : FactStatus) :
    dispute.expected a n p = .established ↔
      a = .established ∧ (n = .established ∨ p = .established) := by
  simp only [dispute, both, either]

theorem highest_not_enough :
    standard.expected .negated .established = .established ∧
    dispute.expected .established .negated .negated = .negated := by decide

/-- 对同一产品质量检验机构分别检查法定考核要求及其履行。 -/
@[legal_model] structure PublicData where
  required : FactStatus
  assessedAsRequired : FactStatus

@[legal_model] def publicData :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → PublicData) :=
  ⟨{ source := ⟨⟨.registered "cn_05_005", "2018-10-26", 22, "1"⟩,
        "为社会提供公证数据的产品质量检验机构，必须经省级以上人民政府计量行政部门对其计量检定、测试的能力和可靠性考核合格。"⟩
     methods := [.literal]
     conclusion := "为社会提供公证数据时，须经省级以上政府计量行政部门对计量检定、测试的能力和可靠性考核合格。"
     scopeNote := "假定属于产品质量检验机构，按同次考核核对机关和考核内容，不判断其他准入条件。"
     externalFacts := ["是否为社会提供公证数据、考核机关是否为省级以上政府计量行政部门、能力及可靠性是否分别考核合格。"] },
   fun supplies competentAuthority ability reliability =>
     ⟨supplies, supplies.and (competentAuthority.and (ability.and reliability))⟩⟩

theorem assessment_iff (s a c r : FactStatus) :
    (publicData.expected s a c r).assessedAsRequired = .established ↔
      s = .established ∧ a = .established ∧ c = .established ∧ r = .established := by
  simp only [publicData, both]

theorem wrong_authority (c r : FactStatus) :
    (publicData.expected .established .negated c r).required = .established ∧
    (publicData.expected .established .negated c r).assessedAsRequired = .negated := by
  cases c <;> cases r <;> decide

theorem assessment_not_a_dispute_basis :
    (publicData.expected .established .established .established .established).assessedAsRequired =
      .established ∧ dispute.expected .established .negated .negated = .negated := by decide


/-! ## 补齐第9条第1款目录制定授权规则及第9、10、20、21、22条 NormVerify 逐条对照投影 -/

/-- 第9条第1款末句：实行强制检定的工作计量器具目录和管理办法由国务院制定。 -/
@[legal_model] def mandatoryCatalogueAuthority : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := LawSource.SourceText.inEdition ⟨"cn_05_005", "2018-10-26"⟩ 9 "1"
        "实行强制检定的工作计量器具的目录和管理办法，由国务院制定。"
     methods := [.literal]
     conclusion := "强制检定工作计量器具目录及管理办法的法定制定机关为国务院。"
     scopeNote := "仅核定制定机关归属，不替代具体目录查询。"
     externalFacts := ["制定主体是否为国务院、规范对象是否属强制检定工作计量器具目录或管理办法。"] },
   fun isStateCouncil coversCatalogue => isStateCouncil.and coversCatalogue⟩

theorem mandatoryCatalogueAuthority_iff (s c : FactStatus) :
    mandatoryCatalogueAuthority.expected s c = .established ↔ s = .established ∧ c = .established :=
  both s c

/-- 计量法第9、10、20、21、22条逐句规范条目分类。 -/
@[legal_model, legal_non_action] inductive VerificationClause where
  | art9CompulsoryScope
  | art9UseProhibition
  | art9CatalogueRulemaking
  | art9OtherPeriodicDuty
  | art10SystemChartDuty
  | art10SystemChartRulemaking
  | art10ProtocolDuty
  | art10NationalProtocolRulemaking
  | art10SubordinateProtocolRulemaking
  | art20InstitutionAuthority
  | art20PersonnelQualification
  | art21DisputeDataBasis
  | art22PublicDataAssessment
  deriving DecidableEq, Repr

@[legal_model] def art9p1CompulsoryClause : LegalModel (List VerificationClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_005", "2018-10-26"⟩ 9 "1"
      "县级以上人民政府计量行政部门对社会公用计量标准器具，部门和企业、事业单位使用的最高计量标准器具，以及用于贸易结算、安全防护、医疗卫生、环境监测方面的列入强制检定目录的工作计量器具，实行强制检定。")
    "第9条第1款首句：县级以上计量行政部门对三类法定计量器具实行强制检定。"
    "对照第9条第1款首句，实体范围判断见 working 与 standard。"
    [.art9CompulsoryScope]

@[legal_model] def art9p1CompulsoryMapping : LegalModel.EnumerationMapping art9p1CompulsoryClause :=
  art9p1CompulsoryClause.mapSingleExplicit
    "县级以上人民政府计量行政部门对社会公用计量标准器具，部门和企业、事业单位使用的最高计量标准器具，以及用于贸易结算、安全防护、医疗卫生、环境监测方面的列入强制检定目录的工作计量器具，实行强制检定"
    [.art9CompulsoryScope]

@[norm_projection] def art9p1CompulsoryProjection : LegalModel.EnumerationProjection art9p1CompulsoryClause :=
  art9p1CompulsoryMapping.statement .duty "县级以上人民政府计量行政部门"
    (decode := art9p1CompulsoryMapping.decodeWrapped "县级以上人民政府计量行政部门")
    (prerequisites := ["属于社会公用计量标准器具、部门和企业事业单位使用的最高计量标准器具，或用于贸易结算、安全防护、医疗卫生、环境监测方面的列入强制检定目录的工作计量器具"])

@[legal_model] def art9p1UseBarClause : LegalModel (List VerificationClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_005", "2018-10-26"⟩ 9 "1"
      "未按照规定申请检定或者检定不合格的，不得使用。")
    "第9条第1款次句：未按规定申请检定或检定不合格的，不得使用。"
    "对照第9条第1款使用禁止句段，实体判断见 useBar。"
    [.art9UseProhibition]

@[legal_model] def art9p1UseBarMapping : LegalModel.EnumerationMapping art9p1UseBarClause :=
  art9p1UseBarClause.mapSingleExplicit "未按照规定申请检定或者检定不合格的，不得使用" [.art9UseProhibition]

@[norm_projection] def art9p1UseBarProjection : LegalModel.EnumerationProjection art9p1UseBarClause :=
  art9p1UseBarMapping.statement .prohibition "使用计量器具的单位和个人"
    (decode := art9p1UseBarMapping.decodeExact
      "不得使用未按照规定申请检定或者检定不合格的计量器具"
      "未按照规定申请检定或者检定不合格的，不得使用")
    (prerequisites := ["未按照规定申请检定或者检定不合格"])

@[legal_model] def art9p1CatalogueClause : LegalModel (List VerificationClause) :=
  mandatoryCatalogueAuthority.withExpected [.art9CatalogueRulemaking]
    (conclusion := "第9条第1款末句：实行强制检定的工作计量器具目录和管理办法由国务院制定。")
    (scopeNote := "对照第9条第1款末句，实体判断见 mandatoryCatalogueAuthority。")

@[legal_model] def art9p1CatalogueMapping : LegalModel.EnumerationMapping art9p1CatalogueClause :=
  art9p1CatalogueClause.mapSingleExplicit "实行强制检定的工作计量器具的目录和管理办法，由国务院制定" [.art9CatalogueRulemaking]

@[norm_projection] def art9p1CatalogueProjection : LegalModel.EnumerationProjection art9p1CatalogueClause :=
  art9p1CatalogueMapping.statement .procedure "国务院"
    (decode := art9p1CatalogueMapping.decodeExact
      "制定实行强制检定的工作计量器具的目录和管理办法"
      "实行强制检定的工作计量器具的目录和管理办法，由国务院制定")

@[legal_model] def art9p2Clause : LegalModel (List VerificationClause) :=
  other.withExpected [.art9OtherPeriodicDuty]
    (conclusion := "第9条第2款：强检以外的计量标准与工作器具由使用单位自行定期检定或送检。")
    (scopeNote := "对照第9条第2款全文，实体判断见 other。")

@[legal_model] def art9p2Mapping : LegalModel.EnumerationMapping art9p2Clause :=
  art9p2Clause.mapSingleExplicit "对前款规定以外的其他计量标准器具和工作计量器具，使用单位应当自行定期检定或者送其他计量检定机构检定" [.art9OtherPeriodicDuty]

@[norm_projection] def art9p2Projection : LegalModel.EnumerationProjection art9p2Clause :=
  art9p2Mapping.statement .duty "使用单位"
    (decode := art9p2Mapping.decodeExact
      "对前款规定以外的其他计量标准器具和工作计量器具，应当自行定期检定或者送其他计量检定机构检定"
      "对前款规定以外的其他计量标准器具和工作计量器具，使用单位应当自行定期检定或者送其他计量检定机构检定")
    (prerequisites := ["属于前款规定以外的其他计量标准器具和工作计量器具"])
    (proceduralTiming := some "定期")

@[legal_model] def art10p1DutyClause : LegalModel (List VerificationClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_005", "2018-10-26"⟩ 10 "1"
      "计量检定必须按照国家计量检定系统表进行。")
    "第10条第1款前句：计量检定必须按照国家计量检定系统表进行。"
    "对照第10条第1款前句，实体合取判断见 procedure。"
    [.art10SystemChartDuty]

@[legal_model] def art10p1DutyMapping : LegalModel.EnumerationMapping art10p1DutyClause :=
  art10p1DutyClause.mapSingleExplicit "计量检定必须按照国家计量检定系统表进行" [.art10SystemChartDuty]

@[norm_projection] def art10p1DutyProjection : LegalModel.EnumerationProjection art10p1DutyClause :=
  art10p1DutyMapping.statement .duty "计量检定机构"

@[legal_model] def art10p1RuleClause : LegalModel (List VerificationClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_005", "2018-10-26"⟩ 10 "1"
      "国家计量检定系统表由国务院计量行政部门制定。")
    "第10条第1款后句：国家计量检定系统表由国务院计量行政部门制定。"
    "对照第10条第1款制定权限句段。"
    [.art10SystemChartRulemaking]

@[legal_model] def art10p1RuleMapping : LegalModel.EnumerationMapping art10p1RuleClause :=
  art10p1RuleClause.mapSingleExplicit "国家计量检定系统表由国务院计量行政部门制定" [.art10SystemChartRulemaking]

@[norm_projection] def art10p1RuleProjection : LegalModel.EnumerationProjection art10p1RuleClause :=
  art10p1RuleMapping.statement .procedure "国务院计量行政部门"
    (decode := art10p1RuleMapping.decodeExact
      "制定国家计量检定系统表"
      "国家计量检定系统表由国务院计量行政部门制定")

@[legal_model] def art10p2DutyClause : LegalModel (List VerificationClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_005", "2018-10-26"⟩ 10 "2"
      "计量检定必须执行计量检定规程。")
    "第10条第2款首句：计量检定必须执行计量检定规程。"
    "对照第10条第2款首句，实体合取判断见 procedure。"
    [.art10ProtocolDuty]

@[legal_model] def art10p2DutyMapping : LegalModel.EnumerationMapping art10p2DutyClause :=
  art10p2DutyClause.mapSingleExplicit "计量检定必须执行计量检定规程" [.art10ProtocolDuty]

@[norm_projection] def art10p2DutyProjection : LegalModel.EnumerationProjection art10p2DutyClause :=
  art10p2DutyMapping.statement .duty "计量检定机构"

@[legal_model] def art10p2NationalClause : LegalModel (List VerificationClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_005", "2018-10-26"⟩ 10 "2"
      "国家计量检定规程由国务院计量行政部门制定。")
    "第10条第2款次句：国家计量检定规程由国务院计量行政部门制定。"
    "对照第10条第2款国家规程制定句段。"
    [.art10NationalProtocolRulemaking]

@[legal_model] def art10p2NationalMapping : LegalModel.EnumerationMapping art10p2NationalClause :=
  art10p2NationalClause.mapSingleExplicit "国家计量检定规程由国务院计量行政部门制定" [.art10NationalProtocolRulemaking]

@[norm_projection] def art10p2NationalProjection : LegalModel.EnumerationProjection art10p2NationalClause :=
  art10p2NationalMapping.statement .procedure "国务院计量行政部门"
    (decode := art10p2NationalMapping.decodeExact
      "制定国家计量检定规程"
      "国家计量检定规程由国务院计量行政部门制定")

@[legal_model] def art10p2SubClause : LegalModel (List VerificationClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_005", "2018-10-26"⟩ 10 "2"
      "没有国家计量检定规程的，由国务院有关主管部门和省、自治区、直辖市人民政府计量行政部门分别制定部门计量检定规程和地方计量检定规程。")
    "第10条第2款末句：无国家规程时由国务院有关主管部门和省级计量行政部门分别制定部门与地方规程。"
    "对照第10条第2款末句，保留部门与地方分别制定边界。"
    [.art10SubordinateProtocolRulemaking]

@[legal_model] def art10p2SubMapping : LegalModel.EnumerationMapping art10p2SubClause :=
  art10p2SubClause.mapSingleExplicit
    "没有国家计量检定规程的，由国务院有关主管部门和省、自治区、直辖市人民政府计量行政部门分别制定部门计量检定规程和地方计量检定规程"
    [.art10SubordinateProtocolRulemaking]

@[norm_projection] def art10p2SubProjection : LegalModel.EnumerationProjection art10p2SubClause :=
  art10p2SubMapping.statement .procedure "国务院有关主管部门和省、自治区、直辖市人民政府计量行政部门"
    (decode := art10p2SubMapping.decodeExact
      "没有国家计量检定规程的，分别制定部门计量检定规程和地方计量检定规程"
      "没有国家计量检定规程的，由国务院有关主管部门和省、自治区、直辖市人民政府计量行政部门分别制定部门计量检定规程和地方计量检定规程")
    (prerequisites := ["没有国家计量检定规程"])

@[legal_model] def art20p1Clause : LegalModel (List VerificationClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_005", "2018-10-26"⟩ 20 "1"
      "县级以上人民政府计量行政部门可以根据需要设置计量检定机构，或者授权其他单位的计量检定机构，执行强制检定和其他检定、测试任务。")
    "第20条第1款：县级以上计量行政部门按需设置或授权检定机构执行检定、测试任务。"
    "对照第20条第1款全文，实体判断见 task。"
    [.art20InstitutionAuthority]

@[legal_model] def art20p1Mapping : LegalModel.EnumerationMapping art20p1Clause :=
  art20p1Clause.mapSingleExplicit
    "县级以上人民政府计量行政部门可以根据需要设置计量检定机构，或者授权其他单位的计量检定机构，执行强制检定和其他检定、测试任务"
    [.art20InstitutionAuthority]

@[norm_projection] def art20p1Projection : LegalModel.EnumerationProjection art20p1Clause :=
  art20p1Mapping.statement .authority "县级以上人民政府计量行政部门"
    (decode := art20p1Mapping.decodeWrapped "县级以上人民政府计量行政部门")
    (prerequisites := ["根据需要"])

@[legal_model] def art20p2Clause : LegalModel (List VerificationClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_005", "2018-10-26"⟩ 20 "2"
      "执行前款规定的检定、测试任务的人员，必须经考核合格。")
    "第20条第2款：执行检定、测试任务的人员必须经考核合格。"
    "对照第20条第2款全文，实体判断见 task。"
    [.art20PersonnelQualification]

@[legal_model] def art20p2Mapping : LegalModel.EnumerationMapping art20p2Clause :=
  art20p2Clause.mapSingleExplicit "执行前款规定的检定、测试任务的人员，必须经考核合格" [.art20PersonnelQualification]

@[norm_projection] def art20p2Projection : LegalModel.EnumerationProjection art20p2Clause :=
  art20p2Mapping.statement .duty "执行检定、测试任务的人员"
    (decode := art20p2Mapping.decodeWrapped "执行前款规定的检定、测试任务的人员，")
    (prerequisites := ["执行前款规定的检定、测试任务"])

@[legal_model] def art21Clause : LegalModel (List VerificationClause) :=
  dispute.withExpected [.art21DisputeDataBasis]
    (conclusion := "第21条：因计量器具准确度引起的纠纷以国家基准或社会公用标准检定数据为准。")
    (scopeNote := "对照第21条全文，实体判断见 dispute。")

@[legal_model] def art21Mapping : LegalModel.EnumerationMapping art21Clause :=
  art21Clause.mapSingleExplicit "处理因计量器具准确度所引起的纠纷，以国家计量基准器具或者社会公用计量标准器具检定的数据为准" [.art21DisputeDataBasis]

@[norm_projection] def art21Projection : LegalModel.EnumerationProjection art21Clause :=
  art21Mapping.statement .procedure "处理计量器具准确度纠纷的机构"
    (decode := art21Mapping.decodeWrapped "处理因计量器具准确度所引起的纠纷，")
    (prerequisites := ["处理因计量器具准确度所引起的纠纷"])

@[legal_model] def art22Clause : LegalModel (List VerificationClause) :=
  publicData.withExpected [.art22PublicDataAssessment]
    (conclusion := "第22条：为社会提供公证数据的质检机构须经省级以上计量行政部门考核合格。")
    (scopeNote := "对照第22条全文，实体判断见 publicData。")

@[legal_model] def art22Mapping : LegalModel.EnumerationMapping art22Clause :=
  art22Clause.mapSingleExplicit "为社会提供公证数据的产品质量检验机构，必须经省级以上人民政府计量行政部门对其计量检定、测试的能力和可靠性考核合格"
  [.art22PublicDataAssessment]

@[norm_projection] def art22Projection : LegalModel.EnumerationProjection art22Clause :=
  art22Mapping.statement .duty "为社会提供公证数据的产品质量检验机构"
    (decode := art22Mapping.decodeWrapped "为社会提供公证数据的产品质量检验机构，")

end CnLaw.Semantics.Economic.Metrology.VerificationEvidence
