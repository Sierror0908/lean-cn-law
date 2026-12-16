import CnLaw.Kernel.LegalModel.Attributes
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

end CnLaw.Semantics.HigherEducation.Establishment
