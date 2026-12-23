import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国核安全法》许可申请、审评与停闭衔接
2017年9月1日通过，2018年1月1日施行。第22条第3款、第23、25、29条、
第30条第1款及第33条。原文见 https://www.mee.gov.cn/ywgz/fgbz/fl/202110/t20211028_958223.shtml

每次核对同一设施、同一事项。证据冲突尚未排解的事实填未定。
程序要求满足不推出已经发证。各项报送均指向国务院核安全监督管理部门。
-/

namespace CnLaw.Semantics.NuclearSafety.Licensing
open CnLaw CnLaw.Organization

/-- 仅在适用情境已确认时评价履行。情境不符或待核均不对当事人下结论。 -/
@[legal_auxiliary "通用三值结果的适用域保护，不定义任何主体资格或法律条件。"]
def withinScope (scope result : FactStatus) : FactStatus :=
  if scope = .established then result else .undetermined

/-- 核对要求变更时的报批义务及已经报请的情况，不能据此认定获批。 -/
@[legal_model] def change :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_066", "2017-09-01", 22, "3"⟩,
        "核设施营运单位要求变更许可文件规定条件的，应当报国务院核安全监督管理部门批准。"⟩
     methods := [.literal]
     conclusion := "营运单位要求变更许可文件规定条件即须报批。已经报请时不再标记为尚未报请。"
     scopeNote := "只核本款义务和应报未报状态，不判断实际变更效力。"
     externalFacts := ["营运单位身份、要求变更许可文件规定条件、已向主管部门报请批准。"] },
   fun operator request filed =>
     let duty := withinScope operator request
     (duty, withinScope operator (request.and filed.not))⟩

theorem change_unfiled_iff (o r f : FactStatus) :
    (change.expected o r f).2 = .established ↔
      o = .established ∧ r = .established ∧ f = .negated := by
  cases o <;> cases r <;> cases f <;> decide

theorem change_scope (o r f : FactStatus) (h : o ≠ .established) :
    change.expected o r f = (.undetermined, .undetermined) := by
  simp [change, withinScope, h]

/-- 第23条列举的评估因素及“等”所及的其他适用因素。 -/
@[legal_model, legal_non_action] inductive Factor where
  | geology | seismic | weather | water | environment | population | further
  deriving DecidableEq

@[legal_model] def factors : LegalModel (List Factor) :=
  ⟨{ source := ⟨⟨.registered "cn_04_066", "2017-09-01", 23, "1"⟩,
        "地质、地震、气象、水文、环境和人口分布等因素"⟩
     methods := [.literal]
     conclusion := "逐项查六项评估，另核其他适用因素是否已全部评估。"
     scopeNote := "等字保留开放范围，不自行指定新因素。" },
   [.geology, .seismic, .weather, .water, .environment, .population, .further]⟩

@[legal_model] def factorTerms : LegalModel.EnumerationMapping factors :=
  { entries := [("地质", [.geology]), ("地震", [.seismic]), ("气象", [.weather]),
      ("水文", [.water]), ("环境", [.environment]), ("人口分布", [.population]),
      ("等因素", [.further])] }

/-- 第一项核对提交阶段，第二项再查审查合格后取得意见书的顺序。 -/
@[legal_model] def siting : LegalModel (FactStatus → (Factor → FactStatus) →
    FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_066", "2017-09-01", 23, "1"⟩,
        "核设施营运单位应当对地质、地震、气象、水文、环境和人口分布等因素进行科学评估，在满足核安全技术评价要求的前提下，向国务院核安全监督管理部门提交核设施选址安全分析报告，经审查符合核安全要求后，取得核设施场址选择审查意见书。"⟩
     methods := [.literal]
     conclusion := "以技术评价要求已满足为提交前提。完整程序另需报告经审查合格并在其后取得意见书。"
     scopeNote := "不判断建造许可。其他因素确认无适用项才可按已齐处理。"
     externalFacts := ["营运单位、各因素科学评估、提交时技术条件、报告提交、审查合格、审查结束后取得意见书（与审查结论分开取证）。"] },
   fun operator assessed technical submitted reviewed issuedAfter =>
     let filing := (FactStatus.all (factors.expected.map assessed)).and (technical.and submitted)
     (withinScope operator filing, withinScope operator (filing.and (reviewed.and issuedAfter)))⟩

theorem siting_sequence (a : Factor → FactStatus) (t s r i : FactStatus) :
    (siting.expected .established a t s r i).2 = .established ↔
      ((∀ x ∈ factors.expected, a x = .established) ∧ t = .established ∧ s = .established) ∧
        r = .established ∧ i = .established := by
  simp only [siting, withinScope, ite_true, FactStatus.and_eq_established_iff,
    FactStatus.all_eq_established_iff, List.forall_mem_map]

theorem filing_without_opinion (r : FactStatus) :
    siting.expected .established (fun _ => .established) .established .established r .negated =
      (.established, .negated) := by
  cases r <;> decide

example : (siting.expected .established (fun x => if x = .further then .undetermined else .established)
    .established .established .established .established).2 = .undetermined := by decide

/-- 两个阶段的文件按用途分别核定。末项为本阶段依法另需的全部材料。 -/
@[legal_model, legal_non_action] inductive Document where
  | buildForm | preliminary | retireForm | safety | environment | quality | other
  deriving DecidableEq

@[legal_model] def constructionDocs : LegalModel (List Document) :=
  ⟨{ source := ⟨⟨.registered "cn_04_066", "2017-09-01", 25, "1"⟩,
        "核设施建造前，核设施营运单位应当向国务院核安全监督管理部门提出建造申请，并提交下列材料："⟩
     methods := [.literal]
     supporting := [
       ⟨⟨⟨.registered "cn_04_066", "2017-09-01", 25, "1.1"⟩,
        "（一）核设施建造申请书；"⟩, .relatedProvision, "建造申请第1项。"⟩,
       ⟨⟨⟨.registered "cn_04_066", "2017-09-01", 25, "1.2"⟩,
        "（二）初步安全分析报告；"⟩, .relatedProvision, "建造申请第2项。"⟩,
       ⟨⟨⟨.registered "cn_04_066", "2017-09-01", 25, "1.3"⟩,
        "（三）环境影响评价文件；"⟩, .relatedProvision, "建造申请第3项。"⟩,
       ⟨⟨⟨.registered "cn_04_066", "2017-09-01", 25, "1.4"⟩,
        "（四）质量保证文件；"⟩, .relatedProvision, "建造申请第4项。"⟩,
       ⟨⟨⟨.registered "cn_04_066", "2017-09-01", 25, "1.5"⟩,
        "（五）法律、行政法规规定的其他材料。"⟩, .relatedProvision, "建造申请第5项。"⟩]
     conclusion := "按本款五项核对建造材料。第五项限法律、行政法规规定。"
     scopeNote := "其他材料按本阶段核实，不能用另一阶段的文件清单替代。" },
   [.buildForm, .preliminary, .environment, .quality, .other]⟩

@[legal_model] def constructionTerms : LegalModel.EnumerationMapping constructionDocs :=
  { entries := [("核设施建造申请书", [.buildForm]),
      ("初步安全分析报告", [.preliminary]),
      ("环境影响评价文件", [.environment]),
      ("质量保证文件", [.quality]),
      ("法律、行政法规规定的其他材料", [.other])] }

@[legal_model] def construction :
    LegalModel (FactStatus → FactStatus → (Document → FactStatus) → FactStatus) :=
  ⟨{ source := constructionDocs.reading.source
     methods := [.literal]
     conclusion := "建造开始前既要提出申请，又要提交本阶段全部适用材料。"
     scopeNote := "仅查申请程序。确认无其他法定材料时末项满足，范围未明时末项未定。"
     externalFacts := ["营运单位身份、建造前向主管部门提出申请、各项材料在建造前已向该部门提交。"] },
   fun operator applied files =>
     withinScope operator (applied.and (FactStatus.all (constructionDocs.expected.map files)))⟩

theorem construction_iff (b : FactStatus) (f : Document → FactStatus) :
    construction.expected .established b f = .established ↔
      b = .established ∧ f .buildForm = .established ∧ f .preliminary = .established ∧
      f .environment = .established ∧ f .quality = .established ∧ f .other = .established := by
  simp [construction, constructionDocs, withinScope, FactStatus.all, FactStatus.and_eq_established_iff]

@[legal_model] def retirementDocs : LegalModel (List Document) :=
  ⟨{ source := ⟨⟨.registered "cn_04_066", "2017-09-01", 30, "1"⟩,
        "核设施退役前，核设施营运单位应当向国务院核安全监督管理部门提出退役申请，并提交下列材料："⟩
     methods := [.literal]
     supporting := [
       ⟨⟨⟨.registered "cn_04_066", "2017-09-01", 30, "1.1"⟩,
        "（一）核设施退役申请书；"⟩, .relatedProvision, "退役申请第1项。"⟩,
       ⟨⟨⟨.registered "cn_04_066", "2017-09-01", 30, "1.2"⟩,
        "（二）安全分析报告；"⟩, .relatedProvision, "退役申请第2项。"⟩,
       ⟨⟨⟨.registered "cn_04_066", "2017-09-01", 30, "1.3"⟩,
        "（三）环境影响评价文件；"⟩, .relatedProvision, "退役申请第3项。"⟩,
       ⟨⟨⟨.registered "cn_04_066", "2017-09-01", 30, "1.4"⟩,
        "（四）质量保证文件；"⟩, .relatedProvision, "退役申请第4项。"⟩,
       ⟨⟨⟨.registered "cn_04_066", "2017-09-01", 30, "1.5"⟩,
        "（五）法律、行政法规规定的其他材料。"⟩, .relatedProvision, "退役申请第5项。"⟩]
     conclusion := "按本款五项核对退役材料。第五项限法律、行政法规规定。"
     scopeNote := "其他材料按本阶段核实，不能用另一阶段的文件清单替代。" },
   [.retireForm, .safety, .environment, .quality, .other]⟩

@[legal_model] def retirementTerms : LegalModel.EnumerationMapping retirementDocs :=
  { entries := [("核设施退役申请书", [.retireForm]),
      ("安全分析报告", [.safety]),
      ("环境影响评价文件", [.environment]),
      ("质量保证文件", [.quality]),
      ("法律、行政法规规定的其他材料", [.other])] }

@[legal_model] def retirement :
    LegalModel (FactStatus → FactStatus → (Document → FactStatus) → FactStatus) :=
  ⟨{ source := retirementDocs.reading.source
     methods := [.literal]
     conclusion := "退役开始前既要提出申请，又要提交本阶段全部适用材料。"
     scopeNote := "仅查申请程序。确认无其他法定材料时末项满足，范围未明时末项未定。"
     externalFacts := ["营运单位身份、退役前向主管部门提出申请、各项材料在退役前已向该部门提交。"] },
   fun operator applied files =>
     withinScope operator (applied.and (FactStatus.all (retirementDocs.expected.map files)))⟩

theorem retirement_iff (b : FactStatus) (f : Document → FactStatus) :
    retirement.expected .established b f = .established ↔
      b = .established ∧ f .retireForm = .established ∧ f .safety = .established ∧
      f .environment = .established ∧ f .quality = .established ∧ f .other = .established := by
  simp [retirement, retirementDocs, withinScope, FactStatus.all, FactStatus.and_eq_established_iff]

/-- 固定两份申请书及共同文件均齐，只改变两项报告的提交证据。 -/
theorem reports_separate (p s : FactStatus) :
    let f : Document → FactStatus := fun d =>
      if d = .preliminary then p else if d = .safety then s else .established
    construction.expected .established .established f = p ∧
      retirement.expected .established .established f = s := by
  cases p <;> cases s <;> decide

theorem other_documents (x : FactStatus) :
    let f : Document → FactStatus := fun d => if d = .other then x else .established
    construction.expected .established .established f = x ∧
      retirement.expected .established .established f = x := by
  cases x <;> decide

theorem filing_scope (o b : FactStatus) (f : Document → FactStatus) (h : o ≠ .established) :
    construction.expected o b f = .undetermined ∧ retirement.expected o b f = .undetermined := by
  simp [construction, retirement, withinScope, h]

/-- 第29条停闭期间须为退役保障的对象。 -/
@[legal_model, legal_non_action] inductive Resource where
  | functions | personnel | records
  deriving DecidableEq

@[legal_model] def resources : LegalModel (List Resource) :=
  ⟨{ source := ⟨⟨.registered "cn_04_066", "2017-09-01", 29, "1"⟩,
        "基本功能、技术人员和文件"⟩
     methods := [.literal]
     conclusion := "三类保障并列，任一项欠缺都无法确认齐备。"
     scopeNote := "仅指退役所需的保障。" },
   [.functions, .personnel, .records]⟩

@[legal_model] def resourceTerms : LegalModel.EnumerationMapping resources :=
  { entries := [("基本功能", [.functions]), ("技术人员", [.personnel]), ("文件", [.records])] }

@[legal_model] def shutdown : LegalModel (FactStatus → FactStatus → FactStatus →
    FactStatus → (Resource → FactStatus) → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_066", "2017-09-01", 29, "1"⟩,
        "核设施终止运行后，核设施营运单位应当采取安全的方式进行停闭管理，保证停闭期间的安全，确保退役所需的基本功能、技术人员和文件。"⟩
     methods := [.literal]
     conclusion := "终止运行后同时检查管理方式、期间安全和退役保障。"
     scopeNote := "未确认终止运行时不评价停闭履行。留存文件不表明退役申请已提交。"
     externalFacts := ["营运单位、终止运行、管理方式安全、停闭期间安全、三类保障。"] },
   fun operator ended method safe kept =>
     withinScope (operator.and ended)
       (method.and (safe.and (FactStatus.all (resources.expected.map kept))))⟩

theorem shutdown_iff (o e m s : FactStatus) (k : Resource → FactStatus) :
    shutdown.expected o e m s k = .established ↔
      (o = .established ∧ e = .established) ∧ m = .established ∧ s = .established ∧
      k .functions = .established ∧ k .personnel = .established ∧ k .records = .established := by
  by_cases h : o = .established ∧ e = .established <;>
    simp [shutdown, resources, withinScope, h, FactStatus.all,
    FactStatus.and_eq_established_iff]

theorem preservation_without_application (f : Document → FactStatus) :
    shutdown.expected .established .established .established .established
      (fun _ => .established) = .established ∧
    retirement.expected .established .negated f = .negated := by
  exact ⟨rfl, rfl⟩

/-- 同一次审查的委托是否合规，以及受托单位对结论所负责任是否触发。 -/
@[legal_model] def appraisal :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_066", "2017-09-01", 33, "1"⟩,
        "国务院核安全监督管理部门组织安全技术审查时，应当委托与许可申请单位没有利益关系的技术支持单位进行技术审评。受委托的技术支持单位应当对其技术评价结论的真实性、准确性负责。"⟩
     methods := [.literal]
     conclusion := "委托须选与申请单位无利益关系的技术支持单位。已受托者对结论的真实性和准确性负责。"
     scopeNote := "第二句按实际受托身份判断，不从委托不合规推出免责，也不判断结论真假或处罚。"
     externalFacts := ["主管部门组织安全技术审查、已委托该技术支持单位审评、该单位与申请单位有利益关系。"] },
   fun review engaged interest =>
     (withinScope review (engaged.and interest.not), withinScope review engaged)⟩

theorem independent_appraisal (r e i : FactStatus) :
    (appraisal.expected r e i).1 = .established ↔
      r = .established ∧ e = .established ∧ i = .negated := by
  cases r <;> cases e <;> cases i <;> decide

theorem responsibility_survives (i : FactStatus) :
    appraisal.expected .established .established i = (i.not, .established) := by
  cases i <;> decide

-- 两阶段清单相似，独立核对条号及各项定位，防止复制时错引。
example :
    [change.reading, factors.reading, siting.reading, constructionDocs.reading,
      resources.reading, shutdown.reading, retirementDocs.reading, appraisal.reading].map
        (fun r => (r.source.provision.article, r.source.provision.paragraph)) =
      [(22, "3"), (23, "1"), (23, "1"), (25, "1"), (29, "1"), (29, "1"),
       (30, "1"), (33, "1")] := by decide

example :
    [constructionDocs.reading, retirementDocs.reading].map (fun r =>
      r.supporting.map (fun a => (a.source.provision.article, a.source.provision.paragraph))) =
      [[(25, "1.1"), (25, "1.2"), (25, "1.3"), (25, "1.4"), (25, "1.5")],
       [(30, "1.1"), (30, "1.2"), (30, "1.3"), (30, "1.4"), (30, "1.5")]] := by decide

/-! ### 第 22、23、25、29、30、33 条全量官方条款单元映射与 NormVerify 结构化对照 -/

/-- 第 22、23、25、29、30、33 条全部官方款项规范单元标识。 -/
@[legal_model, legal_non_action]
inductive LicensingNormUnit where
  | art22p1
  | art22p2
  | art22p3
  | art23p1
  | art25p1Intro
  | art25p1Item1
  | art25p1Item2
  | art25p1Item3
  | art25p1Item4
  | art25p1Item5
  | art29p1
  | art30p1Intro
  | art30p1Item1
  | art30p1Item2
  | art30p1Item3
  | art30p1Item4
  | art30p1Item5
  | art30p2
  | art30p3
  | art33p1Entrust
  | art33p1Responsibility
  deriving DecidableEq, Repr

@[legal_model] def art22p1Model : LegalModel (List LicensingNormUnit) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_066", "2017-09-01", 22, "1"⟩, "国家建立核设施安全许可制度。"⟩
    "第22条第1款确立国家核设施安全许可制度。"
    "仅核对第22条第1款全文与抽取记录对照。"
    [.art22p1]

@[legal_model] def art22p1Mapping : LegalModel.EnumerationMapping art22p1Model :=
  art22p1Model.mapSingleExplicit "国家建立核设施安全许可制度。" [.art22p1]

@[norm_projection] def art22p1Projection : LegalModel.EnumerationProjection art22p1Model :=
  art22p1Mapping.statement .other "国家"
    (decode := art22p1Mapping.decodeWrapped "国家" "。")

@[legal_model] def art22p2Model : LegalModel (List LicensingNormUnit) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_066", "2017-09-01", 22, "2"⟩,
     "核设施营运单位进行核设施选址、建造、运行、退役等活动，应当向国务院核安全监督管理部门申请许可。"⟩
    "第22条第2款规定营运单位进行核设施选址、建造、运行、退役等活动应当申请许可。"
    "仅核对第22条第2款全文与抽取记录对照。"
    [.art22p2]

@[legal_model] def art22p2Mapping : LegalModel.EnumerationMapping art22p2Model :=
  art22p2Model.mapSingleExplicit "核设施营运单位进行核设施选址、建造、运行、退役等活动，应当向国务院核安全监督管理部门申请许可。" [.art22p2]

@[norm_projection] def art22p2Projection : LegalModel.EnumerationProjection art22p2Model :=
  art22p2Mapping.statement .duty "核设施营运单位"
    (decode := art22p2Mapping.decodeWrapped "核设施营运单位" "。")
    (prerequisites := ["进行核设施选址、建造、运行、退役等活动"])

@[legal_model] def art22p3Model : LegalModel (List LicensingNormUnit) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_066", "2017-09-01", 22, "3"⟩,
     "核设施营运单位要求变更许可文件规定条件的，应当报国务院核安全监督管理部门批准。"⟩
    "第22条第3款规定营运单位要求变更许可文件规定条件的应当报批。"
    "仅核对第22条第3款全文与抽取记录对照。"
    [.art22p3]

@[legal_model] def art22p3Mapping : LegalModel.EnumerationMapping art22p3Model :=
  art22p3Model.mapSingleExplicit "核设施营运单位要求变更许可文件规定条件的，应当报国务院核安全监督管理部门批准。" [.art22p3]

@[norm_projection] def art22p3Projection : LegalModel.EnumerationProjection art22p3Model :=
  art22p3Mapping.statement .duty "核设施营运单位"
    (decode := art22p3Mapping.decodeWrapped "核设施营运单位" "。")
    (prerequisites := ["要求变更许可文件规定条件"])

@[legal_model] def art23p1Model : LegalModel (List LicensingNormUnit) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_066", "2017-09-01", 23, "1"⟩,
     "核设施营运单位应当对地质、地震、气象、水文、环境和人口分布等因素进行科学评估，在满足核安全技术评价要求的前提下，向国务院核安全监督管理部门提交核设施选址安全分析报告，经审查符合核安全要求后，取得核设施场址选择审查意见书。"⟩
    "第23条规定营运单位科学评估各因素、提交选址安全分析报告并经审查取得场址选择审查意见书。"
    "仅核对第23条第1款全文与抽取记录对照。"
    [.art23p1]

@[legal_model] def art23p1Mapping : LegalModel.EnumerationMapping art23p1Model :=
  art23p1Model.mapSingleExplicit
    "核设施营运单位应当对地质、地震、气象、水文、环境和人口分布等因素进行科学评估，在满足核安全技术评价要求的前提下，向国务院核安全监督管理部门提交核设施选址安全分析报告，经审查符合核安全要求后，取得核设施场址选择审查意见书。"
    [.art23p1]

@[norm_projection] def art23p1Projection : LegalModel.EnumerationProjection art23p1Model :=
  art23p1Mapping.statement .duty "核设施营运单位"
    (decode := art23p1Mapping.decodeWrapped "核设施营运单位应当" "。")
    (prerequisites := ["满足核安全技术评价要求", "经审查符合核安全要求"])

@[legal_model] def art25p1IntroModel : LegalModel (List LicensingNormUnit) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_066", "2017-09-01", 25, "1"⟩,
     "核设施建造前，核设施营运单位应当向国务院核安全监督管理部门提出建造申请，并提交下列材料："⟩
    "第25条导语规定核设施建造前营运单位应当提出建造申请并提交法定材料。"
    "仅核对第25条第1款导语与抽取记录对照；五项材料另按子项映射。"
    [.art25p1Intro]

@[legal_model] def art25p1IntroMapping : LegalModel.EnumerationMapping art25p1IntroModel :=
  art25p1IntroModel.mapSingleExplicit
    "核设施建造前，核设施营运单位应当向国务院核安全监督管理部门提出建造申请，并提交下列材料："
    [.art25p1Intro]

@[norm_projection] def art25p1IntroProjection : LegalModel.EnumerationProjection art25p1IntroModel :=
  art25p1IntroMapping.statement .duty "核设施营运单位"
    (decode := art25p1IntroMapping.decodeExact
      "向国务院核安全监督管理部门提出建造申请并提交法定材料"
      "核设施建造前，核设施营运单位应当向国务院核安全监督管理部门提出建造申请，并提交下列材料：")
    (prerequisites := ["核设施建造前"])
    (proceduralTiming := some "建造前")

@[legal_model] def art25p1Item1Model : LegalModel (List LicensingNormUnit) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_066", "2017-09-01", 25, "1.1"⟩, "（一）核设施建造申请书；"⟩
    "第25条第（一）项列明核设施建造申请书。"
    "仅映射第25条第1款第（一）项官方子项。"
    [.art25p1Item1]

@[legal_model] def art25p1Item1Mapping : LegalModel.EnumerationMapping art25p1Item1Model :=
  art25p1Item1Model.mapSingleExplicit "（一）核设施建造申请书；" [.art25p1Item1]

@[legal_model] def art25p1Item2Model : LegalModel (List LicensingNormUnit) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_066", "2017-09-01", 25, "1.2"⟩, "（二）初步安全分析报告；"⟩
    "第25条第（二）项列明初步安全分析报告。"
    "仅映射第25条第1款第（二）项官方子项。"
    [.art25p1Item2]

@[legal_model] def art25p1Item2Mapping : LegalModel.EnumerationMapping art25p1Item2Model :=
  art25p1Item2Model.mapSingleExplicit "（二）初步安全分析报告；" [.art25p1Item2]

@[legal_model] def art25p1Item3Model : LegalModel (List LicensingNormUnit) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_066", "2017-09-01", 25, "1.3"⟩, "（三）环境影响评价文件；"⟩
    "第25条第（三）项列明环境影响评价文件。"
    "仅映射第25条第1款第（三）项官方子项。"
    [.art25p1Item3]

@[legal_model] def art25p1Item3Mapping : LegalModel.EnumerationMapping art25p1Item3Model :=
  art25p1Item3Model.mapSingleExplicit "（三）环境影响评价文件；" [.art25p1Item3]

@[legal_model] def art25p1Item4Model : LegalModel (List LicensingNormUnit) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_066", "2017-09-01", 25, "1.4"⟩, "（四）质量保证文件；"⟩
    "第25条第（四）项列明质量保证文件。"
    "仅映射第25条第1款第（四）项官方子项。"
    [.art25p1Item4]

@[legal_model] def art25p1Item4Mapping : LegalModel.EnumerationMapping art25p1Item4Model :=
  art25p1Item4Model.mapSingleExplicit "（四）质量保证文件；" [.art25p1Item4]

@[legal_model] def art25p1Item5Model : LegalModel (List LicensingNormUnit) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_066", "2017-09-01", 25, "1.5"⟩, "（五）法律、行政法规规定的其他材料。"⟩
    "第25条第（五）项列明法律、行政法规规定的其他材料。"
    "仅映射第25条第1款第（五）项官方子项。"
    [.art25p1Item5]

@[legal_model] def art25p1Item5Mapping : LegalModel.EnumerationMapping art25p1Item5Model :=
  art25p1Item5Model.mapSingleExplicit "（五）法律、行政法规规定的其他材料。" [.art25p1Item5]

@[legal_model] def art29p1Model : LegalModel (List LicensingNormUnit) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_066", "2017-09-01", 29, "1"⟩,
     "核设施终止运行后，核设施营运单位应当采取安全的方式进行停闭管理，保证停闭期间的安全，确保退役所需的基本功能、技术人员和文件。"⟩
    "第29条规定核设施终止运行后的停闭管理、安全保证与退役资源保障义务。"
    "仅核对第29条第1款全文与抽取记录对照。"
    [.art29p1]

@[legal_model] def art29p1Mapping : LegalModel.EnumerationMapping art29p1Model :=
  art29p1Model.mapSingleExplicit
    "核设施终止运行后，核设施营运单位应当采取安全的方式进行停闭管理，保证停闭期间的安全，确保退役所需的基本功能、技术人员和文件。"
    [.art29p1]

@[norm_projection] def art29p1Projection : LegalModel.EnumerationProjection art29p1Model :=
  art29p1Mapping.statement .duty "核设施营运单位"
    (decode := art29p1Mapping.decodeWrapped "核设施终止运行后，核设施营运单位应当" "。")
    (prerequisites := ["核设施终止运行后"])
    (proceduralTiming := some "终止运行后")

@[legal_model] def art30p1IntroModel : LegalModel (List LicensingNormUnit) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_066", "2017-09-01", 30, "1"⟩,
     "核设施退役前，核设施营运单位应当向国务院核安全监督管理部门提出退役申请，并提交下列材料："⟩
    "第30条第1款导语规定核设施退役前营运单位应当提出退役申请并提交法定材料。"
    "仅核对第30条第1款导语与抽取记录对照；五项材料另按子项映射。"
    [.art30p1Intro]

@[legal_model] def art30p1IntroMapping : LegalModel.EnumerationMapping art30p1IntroModel :=
  art30p1IntroModel.mapSingleExplicit
    "核设施退役前，核设施营运单位应当向国务院核安全监督管理部门提出退役申请，并提交下列材料："
    [.art30p1Intro]

@[norm_projection] def art30p1IntroProjection : LegalModel.EnumerationProjection art30p1IntroModel :=
  art30p1IntroMapping.statement .duty "核设施营运单位"
    (decode := art30p1IntroMapping.decodeExact
      "向国务院核安全监督管理部门提出退役申请并提交法定材料"
      "核设施退役前，核设施营运单位应当向国务院核安全监督管理部门提出退役申请，并提交下列材料：")
    (prerequisites := ["核设施退役前"])
    (proceduralTiming := some "退役前")

@[legal_model] def art30p1Item1Model : LegalModel (List LicensingNormUnit) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_066", "2017-09-01", 30, "1.1"⟩, "（一）核设施退役申请书；"⟩
    "第30条第1款第（一）项列明核设施退役申请书。"
    "仅映射第30条第1款第（一）项官方子项。"
    [.art30p1Item1]

@[legal_model] def art30p1Item1Mapping : LegalModel.EnumerationMapping art30p1Item1Model :=
  art30p1Item1Model.mapSingleExplicit "（一）核设施退役申请书；" [.art30p1Item1]

@[legal_model] def art30p1Item2Model : LegalModel (List LicensingNormUnit) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_066", "2017-09-01", 30, "1.2"⟩, "（二）安全分析报告；"⟩
    "第30条第1款第（二）项列明安全分析报告。"
    "仅映射第30条第1款第（二）项官方子项。"
    [.art30p1Item2]

@[legal_model] def art30p1Item2Mapping : LegalModel.EnumerationMapping art30p1Item2Model :=
  art30p1Item2Model.mapSingleExplicit "（二）安全分析报告；" [.art30p1Item2]

@[legal_model] def art30p1Item3Model : LegalModel (List LicensingNormUnit) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_066", "2017-09-01", 30, "1.3"⟩, "（三）环境影响评价文件；"⟩
    "第30条第1款第（三）项列明环境影响评价文件。"
    "仅映射第30条第1款第（三）项官方子项。"
    [.art30p1Item3]

@[legal_model] def art30p1Item3Mapping : LegalModel.EnumerationMapping art30p1Item3Model :=
  art30p1Item3Model.mapSingleExplicit "（三）环境影响评价文件；" [.art30p1Item3]

@[legal_model] def art30p1Item4Model : LegalModel (List LicensingNormUnit) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_066", "2017-09-01", 30, "1.4"⟩, "（四）质量保证文件；"⟩
    "第30条第1款第（四）项列明质量保证文件。"
    "仅映射第30条第1款第（四）项官方子项。"
    [.art30p1Item4]

@[legal_model] def art30p1Item4Mapping : LegalModel.EnumerationMapping art30p1Item4Model :=
  art30p1Item4Model.mapSingleExplicit "（四）质量保证文件；" [.art30p1Item4]

@[legal_model] def art30p1Item5Model : LegalModel (List LicensingNormUnit) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_066", "2017-09-01", 30, "1.5"⟩, "（五）法律、行政法规规定的其他材料。"⟩
    "第30条第1款第（五）项列明法律、行政法规规定的其他材料。"
    "仅映射第30条第1款第（五）项官方子项。"
    [.art30p1Item5]

@[legal_model] def art30p1Item5Mapping : LegalModel.EnumerationMapping art30p1Item5Model :=
  art30p1Item5Model.mapSingleExplicit "（五）法律、行政法规规定的其他材料。" [.art30p1Item5]

@[legal_model] def art30p2Model : LegalModel (List LicensingNormUnit) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_066", "2017-09-01", 30, "2"⟩,
     "核设施退役时，核设施营运单位应当按照合理、可行和尽可能低的原则处理、处置核设施场址的放射性物质，将构筑物、系统和设备的放射性水平降低至满足标准的要求。"⟩
    "第30条第2款规定核设施退役时处理处置放射性物质并降低放射性水平的义务。"
    "仅核对第30条第2款全文与抽取记录对照。"
    [.art30p2]

@[legal_model] def art30p2Mapping : LegalModel.EnumerationMapping art30p2Model :=
  art30p2Model.mapSingleExplicit
    "核设施退役时，核设施营运单位应当按照合理、可行和尽可能低的原则处理、处置核设施场址的放射性物质，将构筑物、系统和设备的放射性水平降低至满足标准的要求。"
    [.art30p2]

@[norm_projection] def art30p2Projection : LegalModel.EnumerationProjection art30p2Model :=
  art30p2Mapping.statement .duty "核设施营运单位"
    (decode := art30p2Mapping.decodeExact
      "按照合理、可行和尽可能低的原则处理、处置放射性物质，将放射性水平降低至满足标准的要求"
      "核设施退役时，核设施营运单位应当按照合理、可行和尽可能低的原则处理、处置核设施场址的放射性物质，将构筑物、系统和设备的放射性水平降低至满足标准的要求。")
    (prerequisites := ["核设施退役时"])
    (proceduralTiming := some "退役时")

@[legal_model] def art30p3Model : LegalModel (List LicensingNormUnit) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_066", "2017-09-01", 30, "3"⟩,
     "核设施退役后，核设施所在地省、自治区、直辖市人民政府环境保护主管部门应当对核设施场址及其周围环境中所含的放射性核素的种类和浓度组织监测。"⟩
    "第30条第3款规定核设施退役后省级环境保护主管部门组织环境监测的义务。"
    "仅核对第30条第3款全文与抽取记录对照。"
    [.art30p3]

@[legal_model] def art30p3Mapping : LegalModel.EnumerationMapping art30p3Model :=
  art30p3Model.mapSingleExplicit
    "核设施退役后，核设施所在地省、自治区、直辖市人民政府环境保护主管部门应当对核设施场址及其周围环境中所含的放射性核素的种类和浓度组织监测。"
    [.art30p3]

@[norm_projection] def art30p3Projection : LegalModel.EnumerationProjection art30p3Model :=
  art30p3Mapping.statement .duty "核设施所在地省、自治区、直辖市人民政府环境保护主管部门"
    (decode := art30p3Mapping.decodeWrapped "核设施退役后，核设施所在地省、自治区、直辖市人民政府环境保护主管部门应当" "。")
    (prerequisites := ["核设施退役后"])
    (proceduralTiming := some "退役后")

@[legal_model] def art33p1EntrustModel : LegalModel (List LicensingNormUnit) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_066", "2017-09-01", 33, "1"⟩,
     "国务院核安全监督管理部门组织安全技术审查时，应当委托与许可申请单位没有利益关系的技术支持单位进行技术审评。"⟩
    "第33条前句规定组织安全技术审查时应当委托无利益关系的技术支持单位审评。"
    "仅核对第33条第1款前句与第一条抽取记录对照。"
    [.art33p1Entrust]

@[legal_model] def art33p1EntrustMapping : LegalModel.EnumerationMapping art33p1EntrustModel :=
  art33p1EntrustModel.mapSingleExplicit
    "国务院核安全监督管理部门组织安全技术审查时，应当委托与许可申请单位没有利益关系的技术支持单位进行技术审评。"
    [.art33p1Entrust]

@[norm_projection] def art33p1EntrustProjection : LegalModel.EnumerationProjection art33p1EntrustModel :=
  art33p1EntrustMapping.statement .duty "国务院核安全监督管理部门"
    (decode := art33p1EntrustMapping.decodeWrapped "国务院核安全监督管理部门组织安全技术审查时，应当" "。")
    (prerequisites := ["组织安全技术审查时"])

@[legal_model] def art33p1ResponsibilityModel : LegalModel (List LicensingNormUnit) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_066", "2017-09-01", 33, "1"⟩,
     "受委托的技术支持单位应当对其技术评价结论的真实性、准确性负责。"⟩
    "第33条后句规定受委托技术支持单位对其技术评价结论的真实性、准确性负责。"
    "仅核对第33条第1款后句与第二条抽取记录对照。"
    [.art33p1Responsibility]

@[legal_model] def art33p1ResponsibilityMapping : LegalModel.EnumerationMapping art33p1ResponsibilityModel :=
  art33p1ResponsibilityModel.mapSingleExplicit
    "受委托的技术支持单位应当对其技术评价结论的真实性、准确性负责。"
    [.art33p1Responsibility]

@[norm_projection] def art33p1ResponsibilityProjection : LegalModel.EnumerationProjection art33p1ResponsibilityModel :=
  art33p1ResponsibilityMapping.statement .duty "受委托的技术支持单位"
    (decode := art33p1ResponsibilityMapping.decodeWrapped "受委托的技术支持单位应当" "。")

end CnLaw.Semantics.NuclearSafety.Licensing
