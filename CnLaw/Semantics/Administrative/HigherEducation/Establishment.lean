import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国高等教育法》设置申请、审批分工与变更
2018-12-29 施行（本次核对 2026-12-15）
https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/201901/t20190117_780649.html

核对第27至30条。申请材料送交与章程内容分开审查。审批、备案、委托评议、
重大事项审批和章程核准分别核定。取得法人资格的起点以有效批准设立日为准，
不由文件齐备、评议或者备案反推出批准。
-/

namespace CnLaw.Semantics.HigherEducation.Establishment
open CnLaw CnLaw.Organization

/-- 向审批机关提交的材料。额外要求和已提交材料须逐一对应，提交状态针对全部适用项目。 -/
@[legal_model] structure Filing where
  report : FactStatus
  feasibility : FactStatus
  charterFiled : FactStatus
  lawfulRequest : FactStatus
  extrasProvided : FactStatus

@[legal_model] def submitted : LegalModel (Filing → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_035", "2018-12-29", 27, "1"⟩,
        "申请设立高等学校的，应当向审批机关提交下列材料："⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_04_035", "2018-12-29", 27, "1.1"⟩,
        "（一）申办报告；"⟩, .relatedProvision, "申请。"⟩,
       ⟨⟨⟨.registered "cn_04_035", "2018-12-29", 27, "1.2"⟩,
        "（二）可行性论证材料；"⟩, .relatedProvision, "论证。"⟩,
       ⟨⟨⟨.registered "cn_04_035", "2018-12-29", 27, "1.3"⟩,
        "（三）章程；"⟩, .relatedProvision, "章程文本。"⟩,
       ⟨⟨⟨.registered "cn_04_035", "2018-12-29", 27, "1.4"⟩,
        "（四）审批机关依照本法规定要求提供的其他材料。"⟩, .relatedProvision, "依本法要求的其他材料。"⟩]
     conclusion := "三项必交，另有法定要求时还要交齐相应材料。"
     scopeNote := "仅判断高校申请的材料交齐与否，不评价材料内容或批准可能。"
     externalFacts := ["报告、论证、章程分别送交，额外要求是否依法提出及相应履行。"] },
   fun f => FactStatus.all [f.report, f.feasibility, f.charterFiled,
     f.lawfulRequest.not.or f.extrasProvided]⟩

theorem additional_documents (q p : FactStatus) :
    submitted.expected ⟨.established, .established, .established, q, p⟩ = .established ↔
      q = .negated ∨ p = .established := by
  cases q <;> cases p <;> decide

theorem uncertain_request :
    submitted.expected ⟨.established, .established, .established, .undetermined, .negated⟩ =
      .undetermined := by decide

theorem cannot_replace_charter (q p : FactStatus) :
    submitted.expected ⟨.established, .established, .negated, q, p⟩ = .negated := rfl

/-- 第28条逐项核对。第十项先独立查有无其他必须写入的事项。 -/
@[legal_model] structure Charter where
  name : FactStatus
  address : FactStatus
  purpose : FactStatus
  scale : FactStatus
  disciplines : FactStatus
  forms : FactStatus
  internalManagement : FactStatus
  funding : FactStatus
  propertyAndFinanceRules : FactStatus
  sponsorRights : FactStatus
  sponsorDuties : FactStatus
  revisionProcedure : FactStatus
  additionalRequired : FactStatus
  additionalCovered : FactStatus

@[legal_model] def contents : LegalModel (Charter → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_035", "2018-12-29", 28, "1"⟩,
        "高等学校的章程应当规定以下事项："⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_04_035", "2018-12-29", 28, "1.1"⟩,
        "（一）学校名称、校址；"⟩, .relatedProvision, "校名与地址。"⟩,
       ⟨⟨⟨.registered "cn_04_035", "2018-12-29", 28, "1.2"⟩,
        "（二）办学宗旨；"⟩, .relatedProvision, "宗旨。"⟩,
       ⟨⟨⟨.registered "cn_04_035", "2018-12-29", 28, "1.3"⟩,
        "（三）办学规模；"⟩, .relatedProvision, "规模。"⟩,
       ⟨⟨⟨.registered "cn_04_035", "2018-12-29", 28, "1.4"⟩,
        "（四）学科门类的设置；"⟩, .relatedProvision, "学科门类。"⟩,
       ⟨⟨⟨.registered "cn_04_035", "2018-12-29", 28, "1.5"⟩,
        "（五）教育形式；"⟩, .relatedProvision, "教育形式。"⟩,
       ⟨⟨⟨.registered "cn_04_035", "2018-12-29", 28, "1.6"⟩,
        "（六）内部管理体制；"⟩, .relatedProvision, "管理体制。"⟩,
       ⟨⟨⟨.registered "cn_04_035", "2018-12-29", 28, "1.7"⟩,
        "（七）经费来源、财产和财务制度；"⟩, .relatedProvision, "经费、财产与财务制度。"⟩,
       ⟨⟨⟨.registered "cn_04_035", "2018-12-29", 28, "1.8"⟩,
        "（八）举办者与学校之间的权利、义务；"⟩, .relatedProvision, "举办者与学校间权利义务。"⟩,
       ⟨⟨⟨.registered "cn_04_035", "2018-12-29", 28, "1.9"⟩,
        "（九）章程修改程序；"⟩, .relatedProvision, "修改程序。"⟩,
       ⟨⟨⟨.registered "cn_04_035", "2018-12-29", 28, "1.10"⟩,
        "（十）其他必须由章程规定的事项。"⟩, .relatedProvision, "其他必备事项。"⟩]
     conclusion := "逐项核对九项明列事项和其余必须规定事项，提交文本不能代替内容检查。"
     scopeNote := "只查章程是否规定相应事项，不评价其具体安排的合法性。"
     externalFacts := ["经费来源、财产及财务制度、举办者与学校之间双方的权利义务等逐项举证，其他必备事项另核。"] },
   fun c => FactStatus.all [c.name, c.address, c.purpose, c.scale, c.disciplines, c.forms,
     c.internalManagement, c.funding, c.propertyAndFinanceRules, c.sponsorRights,
     c.sponsorDuties, c.revisionProcedure, c.additionalRequired.not.or c.additionalCovered]⟩

theorem revision_required (c : Charter) (h : contents.expected c = .established) :
    c.revisionProcedure = .established ∧
      (c.additionalRequired = .negated ∨ c.additionalCovered = .established) := by
  have hx (r s : FactStatus) :
      r.not.or s = .established ↔ r = .negated ∨ s = .established := by
    cases r <;> cases s <;> decide
  simp only [contents, FactStatus.all, FactStatus.and_eq_established_iff, hx, and_true] at h
  exact h.2.2.2.2.2.2.2.2.2.2.2

theorem funding_not_enough (c : Charter) (h : contents.expected c = .established) :
    c.funding = .established ∧ c.propertyAndFinanceRules = .established ∧
      c.sponsorRights = .established ∧ c.sponsorDuties = .established := by
  simp only [contents, FactStatus.all, FactStatus.and_eq_established_iff] at h
  obtain ⟨a,b,d,e,_⟩ := h.2.2.2.2.2.2.2
  exact ⟨a,b,d,e⟩

theorem submitted_with_missing_address :
    submitted.expected ⟨.established,.established,.established,.negated,.negated⟩ = .established ∧
    contents.expected ⟨.established,.negated,.established,.established,.established,.established,
      .established,.established,.established,.established,.established,.established,
      .negated,.negated⟩ = .negated := by decide

/-- 三种机关按待核事项分别取证，设立审批与重大变更审批使用不同案卷。 -/
@[legal_model] structure Decisions where
  stateEducation : FactStatus
  provincialGovernment : FactStatus
  provincialEducation : FactStatus

/-- 依次为本科及以上高校、专科高校、其他高等教育机构的设立程序核对。
选取已知机构类型对应的分量，不把另两项误作并行义务。 -/
@[legal_model] def establishment :
    LegalModel (Decisions → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_035", "2018-12-29", 29, "1"⟩,
        "设立实施本科及以上教育的高等学校，由国务院教育行政部门审批；设立实施专科教育的高等学校，由省、自治区、直辖市人民政府审批，报国务院教育行政部门备案；设立其他高等教育机构，由省、自治区、直辖市人民政府教育行政部门审批。审批设立高等学校和其他高等教育机构应当遵守国家有关规定。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_04_035", "2018-12-29", 29, "2"⟩,
        "审批设立高等学校，应当委托由专家组成的评议机构评议。"⟩, .relatedProvision, "审批设立高等学校的专家评议。"⟩]
     conclusion := "本科及以上高校由国务院教育行政部门审批，专科高校由省级政府审批并报国务院教育行政部门备案，均应委托专家组成的评议机构评议。其他高等教育机构由省级教育行政部门审批。"
     scopeNote := "只核对明列的机关、备案和评议，不推定其他高等教育机构不受其他规范约束，不推断审批效力。"
     externalFacts := ["机构类型另核，各机关审批、报国务院教育行政部门备案、委托专家组成的机构评议分别查证。"] },
   fun d filed review => (d.stateEducation.and review,
     (d.provincialGovernment.and filed).and review, d.provincialEducation)⟩

theorem degree_review (d : Decisions) (f r : FactStatus) :
    (establishment.expected d f r).1 = .established ↔
      d.stateEducation = .established ∧ r = .established :=
  FactStatus.and_eq_established_iff _ _

theorem junior_requirements (d : Decisions) (f r : FactStatus) :
    (establishment.expected d f r).2.1 = .established ↔
      (d.provincialGovernment = .established ∧ f = .established) ∧ r = .established := by
  simp only [establishment, FactStatus.and_eq_established_iff]

theorem department_not_government (f r : FactStatus) :
    (establishment.expected ⟨.negated,.negated,.established⟩ f r).2 =
      (.negated, .established) := rfl

theorem missing_filing :
    establishment.expected ⟨.established,.established,.undetermined⟩ .undetermined .established =
      (.established, .undetermined, .undetermined) := by decide

/-- 重大事项与章程修订同时发生，按三种机构类型分别核对两套手续。
central 是管理权限已认定归国务院教育行政部门的事实，否定表示已认定归省级教育行政部门。 -/
@[legal_model] def combinedChange :
    LegalModel (Decisions → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_035", "2018-12-29", 29, "3"⟩,
        "高等学校和其他高等教育机构分立、合并、终止，变更名称、类别和其他重要事项，由本条第一款规定的审批机关审批；修改章程，应当根据管理权限，报国务院教育行政部门或者省、自治区、直辖市人民政府教育行政部门核准。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨establishment.reading.source, .relatedProvision, "重大事项审批机关依第一款划分。"⟩]
     conclusion := "分立、合并、终止、名称类别变更等重要事项由第一款机关审批。同期修章另依管理权限报相应教育行政部门核准。"
     scopeNote := "限两类事项并存且机构分类已确定的程序核对。管理权限未明时保留两种归属均能确认的共同结果。"
     externalFacts := ["相关重大事项审批、章程管理权限，以及中央和省级教育行政部门各自核准情况。"] },
   fun d central national localApproval =>
     let charter := match central with
       | .established => national
       | .negated => localApproval
       | .undetermined => if national = localApproval then national else .undetermined
     (d.stateEducation.and charter, d.provincialGovernment.and charter,
       d.provincialEducation.and charter)⟩

theorem local_charter_for_degree (n : FactStatus) :
    (combinedChange.expected ⟨.established,.negated,.negated⟩ .negated n .negated).1 =
      .negated := rfl

theorem junior_change (d : Decisions) (n p : FactStatus) :
    (combinedChange.expected d .established n p).2.1 = .established ↔
      d.provincialGovernment = .established ∧ n = .established :=
  FactStatus.and_eq_established_iff _ _

theorem authority_unknown (d : Decisions) (h : d.provincialEducation = .established) :
    (combinedChange.expected d .undetermined .established .negated).2.2 = .undetermined ∧
    (combinedChange.expected d .undetermined .negated .negated).2.2 = .negated := by
  simp only [combinedChange, h]
  decide

/-- 高校已经获准设立时，回看指定日是否已到取得法人资格的起点。 -/
@[legal_model] def acquisition : LegalModel (Option Nat → Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_035", "2018-12-29", 30, "1"⟩,
        "高等学校自批准设立之日起取得法人资格。高等学校的校长为高等学校的法定代表人。"⟩
     methods := [.literal]
     conclusion := "自批准设立当日取得法人资格。"
     scopeNote := "只核高等学校的取得时点，不核其后是否仍存续或法定代表人身份。缺失日期不代表未获批准。"
     assumptions := ["采用同一历法下单调递增的自然日序号。"]
     externalFacts := ["实际有效的批准设立日、观察日。"] },
   fun approval day => match approval with
     | none => .undetermined
     | some a => .ofBool (decide (a ≤ day))⟩

theorem first_day (a : Nat) :
    acquisition.expected (some a) a = .established ∧
    acquisition.expected (some (a+1)) a = .negated := by
  have h : ¬ a + 1 ≤ a := by omega
  simp [acquisition, FactStatus.ofBool, h]

theorem after_approval (a d : Nat) (h : a ≤ d) :
    acquisition.expected (some a) d = .established := by
  simp [acquisition, FactStatus.ofBool, h]

theorem unknown_approval_day (d : Nat) :
    acquisition.expected none d = .undetermined := rfl

/-! ## NormVerify 逐条原文—规则机器对照投影（第27、28、29、30条） -/

/-- 第27条：申请设立高等学校提交四类材料义务（含上游抽取省略子项引文之边界）。 -/
@[legal_model, legal_non_action] inductive Art27Filing where
  | submitEstablishmentMaterials
  deriving DecidableEq, Repr

@[legal_model] def art27Scope : LegalModel (List Art27Filing) :=
  ⟨submitted.reading, [.submitEstablishmentMaterials]⟩

@[legal_model] def art27Mapping : LegalModel.EnumerationMapping art27Scope :=
  art27Scope.mapSingle "申请设立高等学校的，应当向审批机关提交下列材料"

@[norm_projection] def art27Projection : LegalModel.EnumerationProjection art27Scope :=
  art27Mapping.statement .duty "申请设立高等学校的申请人"
    (decode := art27Mapping.decodeExact
      "应当向审批机关提交申办报告、可行性论证材料、章程以及审批机关依照本法规定要求提供的其他材料"
      "申请设立高等学校的，应当向审批机关提交下列材料")
    (prerequisites := ["申请设立高等学校"])

/-- 第27条四项材料词项映射（补全上游抽取省略子项原文之完整映射）。 -/
@[legal_model, legal_non_action] inductive Art27Item where
  | report | feasibility | charter | otherRequired
  deriving DecidableEq, Repr

@[legal_model] def art27ItemsScope : LegalModel (List Art27Item) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_035", "2018-12-29"⟩ (.ordinary 27) "1"
    "申请设立高等学校的，应当向审批机关提交下列材料：\n（一）申办报告；\n（二）可行性论证材料；\n（三）章程；\n（四）审批机关依照本法规定要求提供的其他材料。").literalModel
    "明列第27条四项高校设立申请材料。"
    "与统领句投影共同覆盖第27条全部实质原文；受上游抽取省略子项限制保留部分覆盖边界。"
    [.report, .feasibility, .charter, .otherRequired]

@[legal_model] def art27ItemsMapping : LegalModel.EnumerationMapping art27ItemsScope :=
  art27ItemsScope.mapAtoms
    [("申办报告", .report),
     ("可行性论证材料", .feasibility),
     ("章程", .charter),
     ("审批机关依照本法规定要求提供的其他材料", .otherRequired)]

/-- 第28条：高等学校章程应当规定的十项事项（含上游抽取省略子项引文之边界）。 -/
@[legal_model, legal_non_action] inductive Art28Charter where
  | stipulateMandatoryCharterMatters
  deriving DecidableEq, Repr

@[legal_model] def art28Scope : LegalModel (List Art28Charter) :=
  ⟨contents.reading, [.stipulateMandatoryCharterMatters]⟩

@[legal_model] def art28Mapping : LegalModel.EnumerationMapping art28Scope :=
  art28Scope.mapSingle "高等学校的章程应当规定以下事项"

@[norm_projection] def art28Projection : LegalModel.EnumerationProjection art28Scope :=
  art28Mapping.statement .duty "高等学校的章程"
    (decode := art28Mapping.decodeExact
      "应当规定学校名称、校址、办学宗旨、办学规模、学科门类的设置、教育形式、内部管理体制、经费来源、财产和财务制度、举办者与学校之间的权利、义务、章程修改程序以及其他必须由章程规定的事项"
      "高等学校的章程应当规定以下事项")

/-- 第28条十项章程必备事项词项映射（补全上游抽取省略子项原文之完整映射）。 -/
@[legal_model, legal_non_action] inductive Art28Item where
  | nameAndAddress | purpose | scale | disciplines | forms
  | internalManagement | finance | sponsorRightsDuties | revision | otherMandatory
  deriving DecidableEq, Repr

@[legal_model] def art28ItemsScope : LegalModel (List Art28Item) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_035", "2018-12-29"⟩ (.ordinary 28) "1"
    "高等学校的章程应当规定以下事项：\n（一）学校名称、校址；\n（二）办学宗旨；\n（三）办学规模；\n（四）学科门类的设置；\n（五）教育形式；\n（六）内部管理体制；\n（七）经费来源、财产和财务制度；\n（八）举办者与学校之间的权利、义务；\n（九）章程修改程序；\n（十）其他必须由章程规定的事项。").literalModel
    "明列第28条十项高等学校章程必备事项。"
    "与统领句投影共同覆盖第28条全部实质原文；受上游抽取省略子项限制保留部分覆盖边界。"
    [.nameAndAddress, .purpose, .scale, .disciplines, .forms,
     .internalManagement, .finance, .sponsorRightsDuties, .revision, .otherMandatory]

@[legal_model] def art28ItemsMapping : LegalModel.EnumerationMapping art28ItemsScope :=
  art28ItemsScope.mapAtoms
    [("学校名称、校址", .nameAndAddress),
     ("办学宗旨", .purpose),
     ("办学规模", .scale),
     ("学科门类的设置", .disciplines),
     ("教育形式", .forms),
     ("内部管理体制", .internalManagement),
     ("经费来源、财产和财务制度", .finance),
     ("举办者与学校之间的权利、义务", .sponsorRightsDuties),
     ("章程修改程序", .revision),
     ("其他必须由章程规定的事项", .otherMandatory)]

/-- 第29条第1款第1段：国务院教育行政部门审批设立本科及以上高校职权。 -/
@[legal_model, legal_non_action] inductive Art29p1Degree where
  | approveUndergraduateAndAbove
  deriving DecidableEq, Repr

@[legal_model] def art29p1DegreeScope : LegalModel (List Art29p1Degree) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_035", "2018-12-29"⟩ (.ordinary 29) "1"
    "设立实施本科及以上教育的高等学校，由国务院教育行政部门审批；").literalModel
    "设立实施本科及以上教育的高等学校由国务院教育行政部门审批。"
    "对应第29条第1款第1段。"
    [.approveUndergraduateAndAbove]

@[legal_model] def art29p1DegreeMapping : LegalModel.EnumerationMapping art29p1DegreeScope :=
  art29p1DegreeScope.mapSingle "设立实施本科及以上教育的高等学校，由国务院教育行政部门审批"

@[norm_projection] def art29p1DegreeProjection : LegalModel.EnumerationProjection art29p1DegreeScope :=
  art29p1DegreeMapping.statement .authority "国务院教育行政部门"
    (decode := art29p1DegreeMapping.decodeExact
      "审批设立实施本科及以上教育的高等学校"
      "设立实施本科及以上教育的高等学校，由国务院教育行政部门审批")
    (prerequisites := ["设立实施本科及以上教育的高等学校"])

/-- 第29条第1款第2段：省级政府审批设立专科高校并报国务院教育行政部门备案职权。 -/
@[legal_model, legal_non_action] inductive Art29p1Junior where
  | approveJuniorCollegeAndFile
  deriving DecidableEq, Repr

@[legal_model] def art29p1JuniorScope : LegalModel (List Art29p1Junior) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_035", "2018-12-29"⟩ (.ordinary 29) "1"
    "设立实施专科教育的高等学校，由省、自治区、直辖市人民政府审批，报国务院教育行政部门备案；").literalModel
    "设立实施专科教育的高等学校由省级政府审批并报国务院教育行政部门备案。"
    "对应第29条第1款第2段。"
    [.approveJuniorCollegeAndFile]

@[legal_model] def art29p1JuniorMapping : LegalModel.EnumerationMapping art29p1JuniorScope :=
  art29p1JuniorScope.mapSingle "设立实施专科教育的高等学校，由省、自治区、直辖市人民政府审批，报国务院教育行政部门备案"

@[norm_projection] def art29p1JuniorProjection : LegalModel.EnumerationProjection art29p1JuniorScope :=
  art29p1JuniorMapping.statement .authority "省、自治区、直辖市人民政府"
    (decode := art29p1JuniorMapping.decodeExact
      "审批设立实施专科教育的高等学校，并报国务院教育行政部门备案"
      "设立实施专科教育的高等学校，由省、自治区、直辖市人民政府审批，报国务院教育行政部门备案")
    (prerequisites := ["设立实施专科教育的高等学校"])

/-- 第29条第1款第3段：省级教育行政部门审批设立其他高等教育机构职权。 -/
@[legal_model, legal_non_action] inductive Art29p1Other where
  | approveOtherHigherEdInstitution
  deriving DecidableEq, Repr

@[legal_model] def art29p1OtherScope : LegalModel (List Art29p1Other) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_035", "2018-12-29"⟩ (.ordinary 29) "1"
    "设立其他高等教育机构，由省、自治区、直辖市人民政府教育行政部门审批。").literalModel
    "设立其他高等教育机构由省级政府教育行政部门审批。"
    "对应第29条第1款第3段。"
    [.approveOtherHigherEdInstitution]

@[legal_model] def art29p1OtherMapping : LegalModel.EnumerationMapping art29p1OtherScope :=
  art29p1OtherScope.mapSingle "设立其他高等教育机构，由省、自治区、直辖市人民政府教育行政部门审批"

@[norm_projection] def art29p1OtherProjection : LegalModel.EnumerationProjection art29p1OtherScope :=
  art29p1OtherMapping.statement .authority "省、自治区、直辖市人民政府教育行政部门"
    (decode := art29p1OtherMapping.decodeExact
      "审批设立其他高等教育机构"
      "设立其他高等教育机构，由省、自治区、直辖市人民政府教育行政部门审批")
    (prerequisites := ["设立其他高等教育机构"])

/-- 第29条第1款第4段：审批设立高等学校和其他高等教育机构遵守国家有关规定义务。 -/
@[legal_model, legal_non_action] inductive Art29p1Comply where
  | complyWithNationalApprovalRules
  deriving DecidableEq, Repr

@[legal_model] def art29p1ComplyScope : LegalModel (List Art29p1Comply) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_035", "2018-12-29"⟩ (.ordinary 29) "1"
    "审批设立高等学校和其他高等教育机构应当遵守国家有关规定。").literalModel
    "审批设立高等学校和其他高等教育机构应当遵守国家有关规定。"
    "对应第29条第1款第4段。"
    [.complyWithNationalApprovalRules]

@[legal_model] def art29p1ComplyMapping : LegalModel.EnumerationMapping art29p1ComplyScope :=
  art29p1ComplyScope.mapSingle "审批设立高等学校和其他高等教育机构应当遵守国家有关规定"

@[norm_projection] def art29p1ComplyProjection : LegalModel.EnumerationProjection art29p1ComplyScope :=
  art29p1ComplyMapping.statement .duty "审批机关"
    (prerequisites := ["审批设立高等学校和其他高等教育机构"])

/-- 第29条第2款：审批设立高等学校委托专家评议机构评议程序。 -/
@[legal_model, legal_non_action] inductive Art29p2Review where
  | commissionExpertPanelReview
  deriving DecidableEq, Repr

@[legal_model] def art29p2Scope : LegalModel (List Art29p2Review) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_035", "2018-12-29"⟩ (.ordinary 29) "2"
    "审批设立高等学校，应当委托由专家组成的评议机构评议。").literalModel
    "审批设立高等学校应当委托由专家组成的评议机构评议。"
    "对应第29条第2款。"
    [.commissionExpertPanelReview]

@[legal_model] def art29p2Mapping : LegalModel.EnumerationMapping art29p2Scope :=
  art29p2Scope.mapSingle "审批设立高等学校，应当委托由专家组成的评议机构评议"

@[norm_projection] def art29p2Projection : LegalModel.EnumerationProjection art29p2Scope :=
  art29p2Mapping.statement .procedure "审批机关"
    (prerequisites := ["审批设立高等学校"])

/-- 第29条第3款前段：重大事项由第一款规定审批机关审批职权。 -/
@[legal_model, legal_non_action] inductive Art29p3Major where
  | approveMajorInstitutionalChanges
  deriving DecidableEq, Repr

@[legal_model] def art29p3MajorScope : LegalModel (List Art29p3Major) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_035", "2018-12-29"⟩ (.ordinary 29) "3"
    "高等学校和其他高等教育机构分立、合并、终止，变更名称、类别和其他重要事项，由本条第一款规定的审批机关审批；").literalModel
    "高等学校和其他高等教育机构分立合并终止及重要变更由第一款审批机关审批。"
    "对应第29条第3款前段。"
    [.approveMajorInstitutionalChanges]

@[legal_model] def art29p3MajorMapping : LegalModel.EnumerationMapping art29p3MajorScope :=
  art29p3MajorScope.mapSingle "高等学校和其他高等教育机构分立、合并、终止，变更名称、类别和其他重要事项，由本条第一款规定的审批机关审批"

@[norm_projection] def art29p3MajorProjection : LegalModel.EnumerationProjection art29p3MajorScope :=
  art29p3MajorMapping.statement .authority "本条第一款规定的审批机关"
    (decode := art29p3MajorMapping.decodeExact
      "审批高等学校和其他高等教育机构分立、合并、终止，变更名称、类别和其他重要事项"
      "高等学校和其他高等教育机构分立、合并、终止，变更名称、类别和其他重要事项，由本条第一款规定的审批机关审批")
    (prerequisites := ["高等学校和其他高等教育机构分立、合并、终止，变更名称、类别和其他重要事项"])

/-- 第29条第3款后段：修改章程按管理权限报相应教育行政部门核准程序。 -/
@[legal_model, legal_non_action] inductive Art29p3Charter where
  | submitCharterAmendmentForApproval
  deriving DecidableEq, Repr

@[legal_model] def art29p3CharterScope : LegalModel (List Art29p3Charter) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_035", "2018-12-29"⟩ (.ordinary 29) "3"
    "修改章程，应当根据管理权限，报国务院教育行政部门或者省、自治区、直辖市人民政府教育行政部门核准。").literalModel
    "修改章程应当根据管理权限报相应教育行政部门核准。"
    "对应第29条第3款后段。"
    [.submitCharterAmendmentForApproval]

@[legal_model] def art29p3CharterMapping : LegalModel.EnumerationMapping art29p3CharterScope :=
  art29p3CharterScope.mapSingle "修改章程，应当根据管理权限，报国务院教育行政部门或者省、自治区、直辖市人民政府教育行政部门核准"

@[norm_projection] def art29p3CharterProjection : LegalModel.EnumerationProjection art29p3CharterScope :=
  art29p3CharterMapping.statement .procedure "高等学校"
    (prerequisites := ["修改章程"])

/-- 第30条第1款第1句：高等学校自批准设立之日起取得法人资格效力。 -/
@[legal_model, legal_non_action] inductive Art30p1LegalPerson where
  | acquireLegalPersonStatus
  deriving DecidableEq, Repr

@[legal_model] def art30p1LegalPersonScope : LegalModel (List Art30p1LegalPerson) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_035", "2018-12-29"⟩ (.ordinary 30) "1"
    "高等学校自批准设立之日起取得法人资格。").literalModel
    "高等学校自批准设立之日起取得法人资格。"
    "对应第30条第1款第1句。"
    [.acquireLegalPersonStatus]

@[legal_model] def art30p1LegalPersonMapping : LegalModel.EnumerationMapping art30p1LegalPersonScope :=
  art30p1LegalPersonScope.mapSingle "高等学校自批准设立之日起取得法人资格"

@[norm_projection] def art30p1LegalPersonProjection : LegalModel.EnumerationProjection art30p1LegalPersonScope :=
  art30p1LegalPersonMapping.statement .effect "高等学校"
    (decode := art30p1LegalPersonMapping.decodeWrapped "高等学校")
    (prerequisites := ["批准设立"])
    (proceduralTiming := some "自批准设立之日起")

/-- 第30条第1款第2句：高等学校校长为法定代表人界定。 -/
@[legal_model, legal_non_action] inductive Art30p1Rep where
  | presidentAsLegalRepresentative
  deriving DecidableEq, Repr

@[legal_model] def art30p1RepScope : LegalModel (List Art30p1Rep) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_035", "2018-12-29"⟩ (.ordinary 30) "1"
    "高等学校的校长为高等学校的法定代表人。").literalModel
    "高等学校的校长为高等学校的法定代表人。"
    "对应第30条第1款第2句。"
    [.presidentAsLegalRepresentative]

@[legal_model] def art30p1RepMapping : LegalModel.EnumerationMapping art30p1RepScope :=
  art30p1RepScope.mapSingle "高等学校的校长为高等学校的法定代表人"

@[norm_projection] def art30p1RepProjection : LegalModel.EnumerationProjection art30p1RepScope :=
  art30p1RepMapping.statement .composition "高等学校的校长"
    (decode := art30p1RepMapping.decodeWrapped "高等学校的校长")

/-- 第30条第2款词项映射（上游抽取对同一整句重复产出两条同引文记录，保留完整原文映射并如实呈现部分覆盖边界）。 -/
@[legal_model, legal_non_action] inductive Art30p2Civil where
  | enjoyCivilRightsAndBearCivilLiability
  deriving DecidableEq, Repr

@[legal_model] def art30p2Scope : LegalModel (List Art30p2Civil) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_035", "2018-12-29"⟩ (.ordinary 30) "2"
    "高等学校在民事活动中依法享有民事权利，承担民事责任。").literalModel
    "高等学校在民事活动中依法享有民事权利并承担民事责任。"
    "对应第30条第2款；上游全国抽取层对同一引文重复拆分两条记录，无法按唯一引文投影，如实保留部分覆盖边界。"
    [.enjoyCivilRightsAndBearCivilLiability]

@[legal_model] def art30p2Mapping : LegalModel.EnumerationMapping art30p2Scope :=
  art30p2Scope.mapSingle "高等学校在民事活动中依法享有民事权利，承担民事责任"

end CnLaw.Semantics.HigherEducation.Establishment
