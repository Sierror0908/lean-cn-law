import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国职业教育法》办学、招生、合作实习与企业投入
2022年4月20日修订，2022年5月1日起施行。第33、34、37、40、50、53、58、66条节选。
https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202204/t20220421_620064.html

逐案核实同一主体与事项。事实三值分别表示已证实、已否定、待核（含证据冲突）。
主体不符或未明时不作个案判断。条件成立只表示通过所查项目。金额以分计。
-/

namespace CnLaw.Semantics.VocationalEducation.SchoolEnterprise
open CnLaw CnLaw.Organization

@[legal_auxiliary "对三值证据统一检查适用域，缺少肯定依据时不返回个案结论"]
private def inScope (scope result : FactStatus) : FactStatus :=
  match scope with
  | .established => result
  | _ => .undetermined

@[legal_auxiliary "三值析取的通用证明步骤"]
private theorem eitherYes (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_model, legal_non_action] inductive SchoolItem where
  | charter | staff | resources | funding
  deriving DecidableEq, Repr

@[legal_model] def schoolItems : LegalModel (List SchoolItem) :=
  ⟨{ source := ⟨⟨.registered "cn_04_029", "2022-04-20", 33, "1"⟩,
        "职业学校的设立，应当符合下列基本条件："⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_04_029", "2022-04-20", 33, "1.1"⟩,
        "（一）有组织机构和章程；"⟩, .relatedProvision, "第1项整体核定。"⟩,
       ⟨⟨⟨.registered "cn_04_029", "2022-04-20", 33, "1.2"⟩,
        "（二）有合格的教师和管理人员；"⟩, .relatedProvision, "第2项整体核定。"⟩,
       ⟨⟨⟨.registered "cn_04_029", "2022-04-20", 33, "1.3"⟩,
        "（三）有与所实施职业教育相适应、符合规定标准和安全要求的教学及实习实训场所、设施、设备以及课程体系、教育教学资源等；"⟩, .relatedProvision, "第3项整体核定。"⟩,
       ⟨⟨⟨.registered "cn_04_029", "2022-04-20", 33, "1.4"⟩,
        "（四）有必备的办学资金和与办学规模相适应的稳定经费来源。"⟩, .relatedProvision, "第4项整体核定。"⟩]
     conclusion := "四项并列，项内要求按原文合并核实。"
     scopeNote := "职业学校设立基本条件，不推断已经获批。" },
   [.charter, .staff, .resources, .funding]⟩

@[legal_model] def schoolItemsMapping : LegalModel.EnumerationMapping schoolItems where
  entries :=
    [("有组织机构和章程", [.charter]),
     ("有合格的教师和管理人员", [.staff]),
     ("教学及实习实训场所、设施、设备以及课程体系、教育教学资源等", [.resources]),
     ("有必备的办学资金和与办学规模相适应的稳定经费来源", [.funding])]

@[legal_model, legal_non_action] inductive TrainingItem where
  | management | staff | premises | funds
  deriving DecidableEq, Repr

@[legal_model] def trainingItems : LegalModel (List TrainingItem) :=
  ⟨{ source := ⟨⟨.registered "cn_04_029", "2022-04-20", 34, "1"⟩,
        "职业培训机构的设立，应当符合下列基本条件："⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_04_029", "2022-04-20", 34, "1.1"⟩,
        "（一）有组织机构和管理制度；"⟩, .relatedProvision, "第1项整体核定。"⟩,
       ⟨⟨⟨.registered "cn_04_029", "2022-04-20", 34, "1.2"⟩,
        "（二）有与培训任务相适应的课程体系、教师或者其他授课人员、管理人员；"⟩, .relatedProvision, "第2项整体核定。"⟩,
       ⟨⟨⟨.registered "cn_04_029", "2022-04-20", 34, "1.3"⟩,
        "（三）有与培训任务相适应、符合安全要求的场所、设施、设备；"⟩, .relatedProvision, "第3项整体核定。"⟩,
       ⟨⟨⟨.registered "cn_04_029", "2022-04-20", 34, "1.4"⟩,
        "（四）有相应的经费。"⟩, .relatedProvision, "第4项整体核定。"⟩]
     conclusion := "四项并列，项内要求按原文合并核实。"
     scopeNote := "职业培训机构设立基本条件，不推断已经获批。" },
   [.management, .staff, .premises, .funds]⟩

@[legal_model] def trainingItemsMapping : LegalModel.EnumerationMapping trainingItems where
  entries :=
    [("有组织机构和管理制度", [.management]),
     ("有与培训任务相适应的课程体系、教师或者其他授课人员、管理人员", [.staff]),
     ("有与培训任务相适应、符合安全要求的场所、设施、设备", [.premises]),
     ("有相应的经费", [.funds])]

/-- 资源项含标准、安全和开放列举。资金项拆开核查存量与稳定来源。 -/
@[legal_model] def schoolBasics :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ schoolItems.reading with
     conclusion := "机构和章程、合格师资与管理人员、资源、资金四项均须具备，现有资金不能替代稳定来源。"
     externalFacts := ["学校设立申请、前三项各自整体达标、必备资金、与规模相适应的稳定经费来源。"] },
   fun school charter staff resources capital stable =>
     inScope school (FactStatus.all (schoolItems.expected.map fun
       | .charter => charter
       | .staff => staff
       | .resources => resources
       | .funding => capital.and stable))⟩

theorem school_requirements (c t r m s : FactStatus) :
    schoolBasics.expected .established c t r m s = .established ↔
      c = .established ∧ t = .established ∧ r = .established ∧
      m = .established ∧ s = .established := by
  simp [schoolBasics, inScope, schoolItems, FactStatus.all, FactStatus.and_eq_established_iff]

/-- 工作人员均须适应培训任务。授课人员有替代关系，管理人员仍须具备。 -/
@[legal_model] def trainingBasics :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus → FactStatus) :=
  ⟨{ trainingItems.reading with
     conclusion := "第二项中的教师或者其他授课人员择一即可，课程体系与管理人员均不可缺。"
     externalFacts := ["机构设立申请、组织与制度、课程、教师、其他授课人员、管理人员、场地设施设备适配与安全、经费。"] },
   fun training system courses teachers others managers premises funds =>
     inScope training (FactStatus.all (trainingItems.expected.map fun
       | .management => system
       | .staff => FactStatus.all [courses, teachers.or others, managers]
       | .premises => premises
       | .funds => funds))⟩

theorem training_requirements (s c t o m p f : FactStatus) :
    trainingBasics.expected .established s c t o m p f = .established ↔
      s = .established ∧ c = .established ∧ (t = .established ∨ o = .established) ∧
      m = .established ∧ p = .established ∧ f = .established := by
  simp [trainingBasics, inScope, trainingItems, FactStatus.all, FactStatus.and_eq_established_iff,
    eitherYes, and_assoc]

@[legal_model, legal_non_action] inductive Level where
  | secondary | junior | degree
  deriving DecidableEq, Repr

@[legal_model] def levels : LegalModel (List Level) :=
  ⟨{ source := ⟨⟨.registered "cn_04_029", "2022-04-20", 33, "2"⟩,
        "设立中等职业学校，由县级以上地方人民政府或者有关部门按照规定的权限审批；设立实施专科层次教育的高等职业学校，由省、自治区、直辖市人民政府审批，报国务院教育行政部门备案；设立实施本科及以上层次教育的高等职业学校，由国务院教育行政部门审批。"⟩
     methods := [.literal]
     conclusion := "按所申请设立的学校层次分流，本科计入第三类。"
     scopeNote := "不按校内某个专业倒推学校层次。" },
   [.secondary, .junior, .degree]⟩

@[legal_model] def levelsMapping : LegalModel.EnumerationMapping levels where
  entries :=
    [("中等职业学校", [.secondary]),
     ("实施专科层次教育的高等职业学校", [.junior]),
     ("实施本科及以上层次教育的高等职业学校", [.degree])]

/-- 分别核定有权限的县级以上地方政府、有关部门、省级政府、国务院教育行政部门
的审批以及报国务院教育行政部门备案。未能确认唯一适用的设立类别时传入 none。 -/
@[legal_model] structure Approval where
  localGovernment : FactStatus
  competentDepartment : FactStatus
  provincialGovernment : FactStatus
  centralEducation : FactStatus
  filed : FactStatus

@[legal_model] def procedure : LegalModel (Option Level → Approval → FactStatus) :=
  ⟨{ levels.reading with
     conclusion := "中职按规定权限择一，专科须省级政府审批并报中央教育部门备案，本科及以上由中央教育部门审批。"
     externalFacts := ["各机关审批、权限和备案各自取证，不评价批准效力。"] },
   fun level a => match level with
    | none => .undetermined
    | some .secondary => a.localGovernment.or a.competentDepartment
    | some .junior => a.provincialGovernment.and a.filed
    | some .degree => a.centralEducation⟩

theorem approval_routes (a : Approval) :
    (procedure.expected (some .secondary) a = .established ↔
      a.localGovernment = .established ∨ a.competentDepartment = .established) ∧
    (procedure.expected (some .junior) a = .established ↔
      a.provincialGovernment = .established ∧ a.filed = .established) ∧
    (procedure.expected (some .degree) a = .established ↔ a.centralEducation = .established) ∧
    procedure.expected none a = .undetermined :=
  ⟨eitherYes _ _, FactStatus.and_eq_established_iff _ _, Iff.rfl, rfl⟩

theorem filing_cannot_replace_approval (a : Approval) :
    procedure.expected (some .junior) {a with
      provincialGovernment := .negated
      filed := .established} = .negated := rfl

@[legal_model] def degreeProgram :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_029", "2022-04-20", 33, "3"⟩,
        "专科层次高等职业学校设置的培养高端技术技能人才的部分专业，符合产教深度融合、办学特色鲜明、培养质量较高等条件的，经国务院教育行政部门审批，可以实施本科层次的职业教育。"⟩
     methods := [.literal]
     conclusion := "专科高职的部分专业另核培养对象、综合条件和专业审批。"
     scopeNote := "仅为实施本科职业教育的许可，不产生学校升格。"
     externalFacts := ["专科高职、属于部分专业范围、培养高端技术技能人才、包括深度融合特色与质量在内的条件整体具备、国务院教育行政部门对该专业的审批。"] },
   fun junior subset target conditions approved =>
     inScope junior (FactStatus.all [subset, target, conditions, approved])⟩

theorem program_needs_own_approval (a : Approval) (h : a.provincialGovernment = .established)
    (f : a.filed = .established) (p : FactStatus) :
    procedure.expected (some .junior) a = .established ∧
    (degreeProgram.expected .established .established .established .established p =
      .established ↔ p = .established) := by
  exact ⟨(approval_routes a).2.1.mpr ⟨h, f⟩, by cases p <;> decide⟩

@[legal_model] def exceptionalAdmission :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_029", "2022-04-20", 37, "3"⟩,
        "高等职业学校可以按照国家有关规定，采取文化素质与职业技能相结合的考核方式招收学生；对有突出贡献的技术技能人才，经考核合格，可以破格录取。"⟩
     methods := [.literal]
     conclusion := "技术技能人才有突出贡献仍须考核合格，才有破格录取的选择。"
     scopeNote := "仅限高等职业学校，不确定考核形式或实际录取。"
     externalFacts := ["高职招生、人才身份、突出贡献、考核合格。"] },
   fun higher talent contribution passed =>
     inScope higher (FactStatus.all [talent, contribution, passed])⟩

theorem exceptional_conditions (t c p : FactStatus) :
    exceptionalAdmission.expected .established t c p = .established ↔
      t = .established ∧ c = .established ∧ p = .established := by
  simp [exceptionalAdmission, inScope, FactStatus.all, FactStatus.and_eq_established_iff]

@[legal_model] def agreement :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_029", "2022-04-20", 40, "3"⟩,
        "国家鼓励职业学校在招生就业、人才培养方案制定、师资队伍建设、专业规划、课程设置、教材开发、教学设计、教学实施、质量评价、科学研究、技术服务、科技成果转化以及技术技能创新平台、专业化技术转移机构、实习实训基地建设等方面，与相关行业组织、企业、事业单位等建立合作机制。开展合作的，应当签订协议，明确双方权利义务。"⟩
     methods := [.literal]
     conclusion := "实际开展本款合作触发协议义务，已签但未明确双方权利义务仍有缺项。"
     scopeNote := "依前句核职业学校的合作，不判协议效力。返回义务触发及有缺项。"
     externalFacts := ["职业学校、开展该合作、已签约、双方权利义务明确。"] },
   fun school cooperating signed clear =>
     (inScope school cooperating, inScope school (cooperating.and (signed.and clear).not))⟩

theorem agreement_shortfall (c s d : FactStatus) :
    (agreement.expected .established c s d).2 = .established ↔
      c = .established ∧ (s = .negated ∨ d = .negated) := by
  cases c <;> cases s <;> cases d <;> decide

@[legal_model] def dedicatedAdmission :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_029", "2022-04-20", 53, "2"⟩,
        "高等职业学校和实施职业教育的普通高等学校应当在招生计划中确定相应比例或者采取单独考试办法，专门招收职业学校毕业生。"⟩
     methods := [.literal]
     conclusion := "高职或实施职业教育的普通高校须以计划比例或单独考试专门招收职业学校毕业生。"
     scopeNote := "仅核招生安排，不推断个人录取。"
     externalFacts := ["适用高校、确定相应比例、单独考试、专招职业学校毕业生。"] },
   fun institution quota exam dedicated =>
     inScope institution ((quota.or exam).and dedicated)⟩

theorem dedicated_routes (q e d : FactStatus) :
    dedicatedAdmission.expected .established q e d = .established ↔
      (q = .established ∨ e = .established) ∧ d = .established := by
  simp only [dedicatedAdmission, inScope, FactStatus.and_eq_established_iff, eitherYes]

@[legal_model, legal_non_action] inductive ConditionKind where
  | application | selection | hiring
  deriving DecidableEq, Repr

@[legal_model] def conditions : LegalModel (List ConditionKind) :=
  ⟨{ source := ⟨⟨.registered "cn_04_029", "2022-04-20", 53, "3"⟩,
        "用人单位不得设置妨碍职业学校毕业生平等就业、公平竞争的报考、录用、聘用条件。"⟩
     methods := [.literal]
     conclusion := "禁令覆盖从报考到录聘的三类条件。"
     scopeNote := "按条件类别分别核定。" },
   [.application, .selection, .hiring]⟩

@[legal_model] def conditionMapping : LegalModel.EnumerationMapping conditions where
  entries := [("报考", [.application]), ("录用", [.selection]), ("聘用", [.hiring])]

@[legal_model] def employmentBarrier :
    LegalModel (FactStatus → FactStatus → (ConditionKind → FactStatus) → FactStatus) :=
  ⟨{ conditions.reading with
     conclusion := "分别查报考、录用、聘用条件的妨碍效果，任一环节设置此类条件即命中。"
     scopeNote := "只核对职业学校毕业生的就业禁令，不从学历门槛直接推定妨碍。"
     externalFacts := ["用人单位、针对职业学校毕业生、三个环节分别已设置妨碍平等就业或公平竞争的条件。"] },
   fun employer graduates barrier =>
     inScope (employer.and graduates)
       (conditions.expected.foldr (fun kind rest => (barrier kind).or rest) .negated)⟩

theorem any_barrier (b : ConditionKind → FactStatus) :
    employmentBarrier.expected .established .established b = .established ↔
      b .application = .established ∨ b .selection = .established ∨ b .hiring = .established := by
  simp [employmentBarrier, conditions, inScope, FactStatus.and, eitherYes]

theorem outside_employer (e g : FactStatus) (b : ConditionKind → FactStatus) (he : e ≠ .established) :
    employmentBarrier.expected e g b = .undetermined := by
  cases e <;> cases g <;> simp_all [employmentBarrier, inScope, FactStatus.and]

@[legal_model] def unrelatedPlacement :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_029", "2022-04-20", 50, "2"⟩,
        "不得安排学生从事与所学专业无关的实习实训"⟩
     methods := [.literal]
     conclusion := "须有安排且内容与所学专业无关。"
     scopeNote := "主体为职业学校或职业培训机构，不从岗位匹配证据缺失反推无关。"
     externalFacts := ["适用主体、已安排学生实习实训、内容无关。"] },
   fun provider arranged unrelated => inScope provider (arranged.and unrelated)⟩

theorem unrelated_test (a u : FactStatus) :
    unrelatedPlacement.expected .established a u = .established ↔
      a = .established ∧ u = .established :=
  FactStatus.and_eq_established_iff _ _

@[legal_model, legal_non_action] inductive Channel where
  | service | dispatch | illegal
  deriving DecidableEq, Repr

@[legal_model] def channels : LegalModel (List Channel) :=
  ⟨{ source := ⟨⟨.registered "cn_04_029", "2022-04-20", 50, "2"⟩,
        "不得违反相关规定通过人力资源服务机构、劳务派遣单位，或者通过非法从事人力资源服务、劳务派遣业务的单位或个人组织、安排、管理学生实习实训。"⟩
     methods := [.literal]
     conclusion := "按人力资源服务、劳务派遣和非法经营主体分别核查。"
     scopeNote := "只确定通道，不推断已违反相关规定。" },
   [.service, .dispatch, .illegal]⟩

@[legal_model] def channelsMapping : LegalModel.EnumerationMapping channels where
  entries :=
    [("人力资源服务机构", [.service]),
     ("劳务派遣单位", [.dispatch]),
     ("非法从事人力资源服务、劳务派遣业务的单位或个人", [.illegal])]

@[legal_model] def placementActs : LegalModel (List Shared.ActionVocabulary.Action) :=
  ⟨{ source := ⟨⟨.registered "cn_04_029", "2022-04-20", 50, "2"⟩,
        "组织、安排、管理学生实习实训"⟩
     methods := [.literal]
     conclusion := "组织、安排或管理任一行为均纳入。"
     scopeNote := "只取学生实习实训这一对象。" },
   [.organize, .assign, .manage]⟩

@[legal_model] def placementActsMapping : LegalModel.EnumerationMapping placementActs where
  entries :=
    [("组织", [.organize]),
     ("安排", [.assign]),
     ("管理", [.manage])]

/-- 每个通道分别记录同案行为，避免把不同事件的渠道和行为拼接。 -/
@[legal_model] def viaIntermediary :
    LegalModel (FactStatus → FactStatus → (Channel → Shared.ActionVocabulary.Action → FactStatus) →
      FactStatus) :=
  ⟨{ channels.reading with
     conclusion := "通过所列通道实施任一所列行为，还须违反相关规定。未增加牟利条件。"
     scopeNote := "只核职业学校或职业培训机构一项实习实训行为。"
     externalFacts := ["主体、该行为违反相关规定、经各通道实施各行为。"] },
   fun provider violation evidence =>
     let used := channels.expected.foldr (fun ch rest =>
       placementActs.expected.foldr (fun act acc => (evidence ch act).or acc) rest) .negated
     inScope provider (violation.and used)⟩

theorem intermediary_test (v : FactStatus) (e : Channel → Shared.ActionVocabulary.Action → FactStatus) :
    viaIntermediary.expected .established v e = .established ↔
      v = .established ∧ ∃ c ∈ channels.expected, ∃ a ∈ placementActs.expected,
        e c a = .established := by
  simp [viaIntermediary, inScope, channels, placementActs, FactStatus.and_eq_established_iff,
    eitherYes, or_assoc]

@[legal_model] def fineRange :
    LegalModel (FactStatus → FactStatus → (Channel → Shared.ActionVocabulary.Action → FactStatus) →
      Option Nat → Option (Nat × Nat)) :=
  ⟨{ source := ⟨⟨.registered "cn_04_029", "2022-04-20", 66, "2"⟩,
        "职业学校、职业培训机构违反本法规定，通过人力资源服务机构、劳务派遣单位或者非法从事人力资源服务、劳务派遣业务的单位或个人组织、安排、管理学生实习实训的，由教育行政部门、人力资源社会保障行政部门或者其他有关部门责令改正，没收违法所得，并处违法所得一倍以上五倍以下的罚款；违法所得不足一万元的，按一万元计算。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨channels.reading.source, .relatedProvision, "经所列通道违规组织、安排或管理实习实训。"⟩]
     conclusion := "前述禁令命中时，违法所得不足一万元按一万元作罚款基数，一倍至五倍含两端。"
     scopeNote := "只算学校或培训机构法定罚款幅度，不计算没收、个案减免或第三款中介责任。"
     externalFacts := ["同案第50条第二款事实、核定违法所得金额（分，零与未知分开）。"] },
   fun provider violation evidence gain =>
     match viaIntermediary.expected provider violation evidence, gain with
     | .established, some g =>
       let base := max 1000000 g
       some (base, 5 * base)
     | _, _ => none⟩

theorem range_withheld (p v : FactStatus) (e : Channel → Shared.ActionVocabulary.Action → FactStatus)
    (g : Option Nat) :
    fineRange.expected p v e g = none ↔
      viaIntermediary.expected p v e ≠ .established ∨ g = none := by
  simp only [fineRange]
  cases viaIntermediary.expected p v e <;> cases g <;> simp

theorem fine_formula (p v : FactStatus) (e : Channel → Shared.ActionVocabulary.Action → FactStatus)
    (hit : viaIntermediary.expected p v e = .established) (g : Nat) :
    fineRange.expected p v e (some g) =
      if g < 1000000 then some (1000000, 5000000) else some (g, 5 * g) := by
  simp only [fineRange, hit]
  split <;> congr 2 <;> omega

theorem fine_edges (p v : FactStatus) (e : Channel → Shared.ActionVocabulary.Action → FactStatus)
    (hit : viaIntermediary.expected p v e = .established) :
    let check := fineRange.expected p v e
    check (some 0) = some (1000000, 5000000) ∧
    check (some 1) = some (1000000, 5000000) ∧
    check (some 999999) = some (1000000, 5000000) ∧
    check (some 1000000) = some (1000000, 5000000) ∧
    check (some 1000001) = some (1000001, 5000005) := by
  simp only [fineRange, hit]
  decide

example : fineRange.expected .established .established
    (fun | .dispatch, .manage => .established | _, _ => .negated) (some 0) =
      some (1000000, 5000000) := by decide

@[legal_model] def payrollStandard :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_029", "2022-04-20", 58, "1"⟩,
        "企业应当根据国务院规定的标准，按照职工工资总额一定比例提取和使用职工教育经费。"⟩
     methods := [.literal]
     conclusion := "按职工工资总额计提与按标准使用均须核实。"
     scopeNote := "国务院规定的适用标准另核，本句未给固定百分比。"
     externalFacts := ["企业、按工资总额规定比例提取达标、按该标准使用达标。"] },
   fun enterprise drawn used => inScope enterprise (drawn.and used)⟩

theorem payroll_both (d u : FactStatus) :
    payrollStandard.expected .established d u = .established ↔
      d = .established ∧ u = .established :=
  FactStatus.and_eq_established_iff _ _

@[legal_model, legal_non_action] inductive Purpose where
  | institution | employees | prospective
  deriving DecidableEq, Repr

@[legal_model] def purposes : LegalModel (List Purpose) :=
  ⟨{ source := ⟨⟨.registered "cn_04_029", "2022-04-20", 58, "1"⟩,
        "职工教育经费可以用于举办职业教育机构、对本单位的职工和准备招用人员进行职业教育等合理用途"⟩
     methods := [.literal]
     conclusion := "分别列出办机构、教育在职职工及教育准备招用人员，等合理用途保留其他可能。"
     scopeNote := "仅核费用用途类别，不决定具体支出是否合法。" },
   [.institution, .employees, .prospective]⟩

@[legal_model] def purposeMapping : LegalModel.EnumerationMapping purposes where
  entries := [("举办职业教育机构", [.institution]),
              ("对本单位的职工和准备招用人员进行职业教育", [.employees, .prospective])]

@[legal_model] def permittedPurpose :
    LegalModel (FactStatus → (Purpose → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ purposes.reading with
     conclusion := "命中明列用途或另有合理用途依据均可，未列举且未核定合理性时待定。"
     externalFacts := ["企业、各明列用途、其他用途合理性。"] },
   fun enterprise matchesPurpose other =>
     inScope enterprise (purposes.expected.foldr (fun k acc => (matchesPurpose k).or acc) other)⟩

theorem open_purposes (m : Purpose → FactStatus) (other : FactStatus) :
    permittedPurpose.expected .established m other = .established ↔
      m .institution = .established ∨ m .employees = .established ∨
      m .prospective = .established ∨ other = .established := by
  simp [permittedPurpose, purposes, inScope, eitherYes]

example : permittedPurpose.expected .established (fun _ => .negated) .undetermined =
    .undetermined := by decide

/-- 同口径的职工教育经费总额与其中用于一线职工职业教育的金额（分），
以及外部核定的国家规定比例分子、分母。任一缺证时整组传 none。 -/
@[legal_model] structure Share where
  total : Nat
  frontline : Nat
  numerator : Nat
  denominator : Nat

@[legal_model] def frontlineShare :
    LegalModel (FactStatus → Option Share → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_029", "2022-04-20", 58, "1"⟩,
        "其中用于企业一线职工职业教育的经费应当达到国家规定的比例。"⟩
     methods := [.literal]
     supporting := [⟨purposes.reading.source, .relatedProvision, "其中指向职工教育经费。"⟩]
     conclusion := "达到包括相等，用整数交叉相乘核查一线职工职业教育经费占比。"
     scopeNote := "不封闭合理用途范围。总额为零、分母为零、分子大于分母或部分超过整体均不作结论。"
     externalFacts := ["企业身份、适用国家比例与同口径金额。"] },
   fun enterprise data => inScope enterprise (match data with
     | none => .undetermined
     | some s =>
       if s.total = 0 ∨ s.denominator = 0 ∨ s.total < s.frontline ∨ s.denominator < s.numerator then
         .undetermined
       else .ofBool (decide (s.total * s.numerator ≤ s.frontline * s.denominator)))⟩

theorem share_unknown (e : FactStatus) (s : Share) :
    frontlineShare.expected e none = .undetermined ∧
    (frontlineShare.expected e (some s) = .undetermined ↔
      e ≠ .established ∨ s.total = 0 ∨ s.denominator = 0 ∨
        s.frontline > s.total ∨ s.numerator > s.denominator) := by
  cases e <;> simp [frontlineShare, inScope]
  cases decide (s.total * s.numerator ≤ s.frontline * s.denominator) <;> simp [FactStatus.ofBool] <;> omega

theorem share_test (s : Share) (t : 0 < s.total) (d : 0 < s.denominator)
    (a : s.frontline ≤ s.total) (r : s.numerator ≤ s.denominator) :
    frontlineShare.expected .established (some s) = .established ↔
      s.frontline * s.denominator ≥ s.numerator * s.total := by
  simp [frontlineShare, inScope, Nat.ne_of_gt t, Nat.ne_of_gt d, Nat.not_lt_of_ge a,
    Nat.not_lt_of_ge r, Nat.mul_comm s.numerator, FactStatus.ofBool]
  split <;> simp_all

/-- 总额取分母分，目标为分子分。任意严格介于零与一之间的比例均可检验相邻分值。 -/
theorem share_edges (n d : Nat) (hn : 0 < n) (hd : n < d) :
    let check := fun x => frontlineShare.expected .established (some ⟨d, x, n, d⟩)
    check (n - 1) = .negated ∧ check n = .established ∧ check (n + 1) = .established := by
  have pos : 0 < d := by omega
  have below : (n - 1) * d < d * n := by
    rw [Nat.mul_comm d n]
    exact Nat.mul_lt_mul_of_pos_right (by omega) pos
  rw [Nat.mul_comm d n] at below
  simp [frontlineShare, inScope, Nat.ne_of_gt pos, Nat.not_lt_of_ge (show n - 1 ≤ d by omega),
    Nat.not_lt_of_ge (show n + 1 ≤ d by omega), Nat.not_lt_of_ge (show n ≤ d by omega),
    Nat.not_le_of_gt below, Nat.mul_comm d n, FactStatus.ofBool, Nat.add_mul]

-- 核对同法相邻条号，特别防止两类设立条件的项号串用。
example :
    ([schoolItems.reading, trainingItems.reading, levels.reading, degreeProgram.reading,
      exceptionalAdmission.reading, agreement.reading, dedicatedAdmission.reading,
      employmentBarrier.reading, unrelatedPlacement.reading, channels.reading,
      placementActs.reading, fineRange.reading, payrollStandard.reading,
      purposes.reading, frontlineShare.reading].map (fun r => (r.source.provision.article, r.source.provision.paragraph))) =
    [(33,"1"), (34,"1"), (33,"2"), (33,"3"), (37,"3"), (40,"3"), (53,"2"),
     (53,"3"), (50,"2"), (50,"2"), (50,"2"), (66,"2"), (58,"1"), (58,"1"), (58,"1")] := by rfl

example :
    ((schoolItems.reading.supporting ++ trainingItems.reading.supporting).map
      (fun r => (r.source.provision.article, r.source.provision.paragraph))) =
    [(33,"1.1"), (33,"1.2"), (33,"1.3"), (33,"1.4"),
     (34,"1.1"), (34,"1.2"), (34,"1.3"), (34,"1.4")] := by rfl

/-! ## NormVerify 逐条原文—规则机器对照投影（第33、34、37、40、50、53、58、66条） -/

/-- 第33条第1款：职业学校设立四项基本条件（含上游抽取省略子项引文之边界）。 -/
@[legal_model, legal_non_action] inductive Art33p1Setup where
  | meetVocationalSchoolConditions
  deriving DecidableEq, Repr

@[legal_model] def art33p1Scope : LegalModel (List Art33p1Setup) :=
  ⟨schoolItems.reading, [.meetVocationalSchoolConditions]⟩

@[legal_model] def art33p1Mapping : LegalModel.EnumerationMapping art33p1Scope :=
  art33p1Scope.mapSingle "职业学校的设立，应当符合下列基本条件"

@[norm_projection] def art33p1Projection : LegalModel.EnumerationProjection art33p1Scope :=
  art33p1Mapping.statement .duty "职业学校的设立者"
    (decode := art33p1Mapping.decodeExact
      "符合下列基本条件：有组织机构和章程；有合格的教师和管理人员；有与所实施职业教育相适应、符合规定标准和安全要求的教学及实习实训场所、设施、设备以及课程体系、教育教学资源等；有必备的办学资金和与办学规模相适应的稳定经费来源"
      "职业学校的设立，应当符合下列基本条件")
    (prerequisites := ["设立职业学校"])

/-- 第33条第1款四项设立条件完整词项映射（补全上游抽取省略子项原文之完整映射）。 -/
@[legal_model, legal_non_action] inductive Art33p1Item where
  | charter | staff | resources | funding
  deriving DecidableEq, Repr

@[legal_model] def art33p1ItemsScope : LegalModel (List Art33p1Item) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_029", "2022-04-20"⟩ (.ordinary 33) "1"
    "职业学校的设立，应当符合下列基本条件：\n（一）有组织机构和章程；\n（二）有合格的教师和管理人员；\n（三）有与所实施职业教育相适应、符合规定标准和安全要求的教学及实习实训场所、设施、设备以及课程体系、教育教学资源等；\n（四）有必备的办学资金和与办学规模相适应的稳定经费来源。").literalModel
    "明列第33条第1款四项职业学校设立基本条件。"
    "与统领句投影共同覆盖第33条第1款全部实质原文；受上游抽取省略子项限制保留部分覆盖边界。"
    [.charter, .staff, .resources, .funding]

@[legal_model] def art33p1ItemsMapping : LegalModel.EnumerationMapping art33p1ItemsScope :=
  art33p1ItemsScope.mapAtoms
    [("有组织机构和章程", .charter),
     ("有合格的教师和管理人员", .staff),
     ("有与所实施职业教育相适应、符合规定标准和安全要求的教学及实习实训场所、设施、设备以及课程体系、教育教学资源等", .resources),
     ("有必备的办学资金和与办学规模相适应的稳定经费来源", .funding)]

/-- 第33条第2款：不同层次职业学校设立审批与备案程序。 -/
@[legal_model, legal_non_action] inductive Art33p2Proc where
  | approveAndFileByLevel
  deriving DecidableEq, Repr

@[legal_model] def art33p2Scope : LegalModel (List Art33p2Proc) :=
  ⟨levels.reading, [.approveAndFileByLevel]⟩

@[legal_model] def art33p2Mapping : LegalModel.EnumerationMapping art33p2Scope :=
  art33p2Scope.mapSingle "设立中等职业学校，由县级以上地方人民政府或者有关部门按照规定的权限审批；设立实施专科层次教育的高等职业学校，由省、自治区、直辖市人民政府审批，报国务院教育行政部门备案；设立实施本科及以上层次教育的高等职业学校，由国务院教育行政部门审批"

@[norm_projection] def art33p2Projection : LegalModel.EnumerationProjection art33p2Scope :=
  art33p2Mapping.statement .procedure "县级以上地方人民政府或者有关部门、省、自治区、直辖市人民政府、国务院教育行政部门"
    (prerequisites := ["设立相应层次职业学校"])

/-- 第33条第3款：专科层次高职部分专业经审批实施本科层次职业教育许可。 -/
@[legal_model, legal_non_action] inductive Art33p3Perm where
  | offerUndergraduateVocationalProgram
  deriving DecidableEq, Repr

@[legal_model] def art33p3Scope : LegalModel (List Art33p3Perm) :=
  ⟨degreeProgram.reading, [.offerUndergraduateVocationalProgram]⟩

@[legal_model] def art33p3Mapping : LegalModel.EnumerationMapping art33p3Scope :=
  art33p3Scope.mapSingle "专科层次高等职业学校设置的培养高端技术技能人才的部分专业，符合产教深度融合、办学特色鲜明、培养质量较高等条件的，经国务院教育行政部门审批，可以实施本科层次的职业教育"

@[norm_projection] def art33p3Projection : LegalModel.EnumerationProjection art33p3Scope :=
  art33p3Mapping.statement .permission "专科层次高等职业学校"
    (decode := art33p3Mapping.decodeWrapped "专科层次高等职业学校设置的培养高端技术技能人才的部分专业，符合产教深度融合、办学特色鲜明、培养质量较高等条件的，")
    (prerequisites := ["专科层次高等职业学校设置的培养高端技术技能人才的部分专业，符合产教深度融合、办学特色鲜明、培养质量较高等条件"])

/-- 第34条第1款：职业培训机构设立四项基本条件（含上游抽取省略子项引文之边界）。 -/
@[legal_model, legal_non_action] inductive Art34p1Setup where
  | meetTrainingInstitutionConditions
  deriving DecidableEq, Repr

@[legal_model] def art34p1Scope : LegalModel (List Art34p1Setup) :=
  ⟨trainingItems.reading, [.meetTrainingInstitutionConditions]⟩

@[legal_model] def art34p1Mapping : LegalModel.EnumerationMapping art34p1Scope :=
  art34p1Scope.mapSingle "职业培训机构的设立，应当符合下列基本条件"

@[norm_projection] def art34p1Projection : LegalModel.EnumerationProjection art34p1Scope :=
  art34p1Mapping.statement .duty "职业培训机构的设立者"
    (decode := art34p1Mapping.decodeExact
      "符合下列基本条件：有组织机构和管理制度；有与培训任务相适应的课程体系、教师或者其他授课人员、管理人员；有与培训任务相适应、符合安全要求的场所、设施、设备；有相应的经费"
      "职业培训机构的设立，应当符合下列基本条件")
    (prerequisites := ["设立职业培训机构"])

/-- 第34条第1款四项设立条件完整词项映射（补全上游抽取省略子项原文之完整映射）。 -/
@[legal_model, legal_non_action] inductive Art34p1Item where
  | management | staff | premises | funds
  deriving DecidableEq, Repr

@[legal_model] def art34p1ItemsScope : LegalModel (List Art34p1Item) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_029", "2022-04-20"⟩ (.ordinary 34) "1"
    "职业培训机构的设立，应当符合下列基本条件：\n（一）有组织机构和管理制度；\n（二）有与培训任务相适应的课程体系、教师或者其他授课人员、管理人员；\n（三）有与培训任务相适应、符合安全要求的场所、设施、设备；\n（四）有相应的经费。").literalModel
    "明列第34条第1款四项职业培训机构设立基本条件。"
    "与统领句投影共同覆盖第34条第1款全部实质原文；受上游抽取省略子项限制保留部分覆盖边界。"
    [.management, .staff, .premises, .funds]

@[legal_model] def art34p1ItemsMapping : LegalModel.EnumerationMapping art34p1ItemsScope :=
  art34p1ItemsScope.mapAtoms
    [("有组织机构和管理制度", .management),
     ("有与培训任务相适应的课程体系、教师或者其他授课人员、管理人员", .staff),
     ("有与培训任务相适应、符合安全要求的场所、设施、设备", .premises),
     ("有相应的经费", .funds)]

/-- 第34条第2款：职业培训机构设立变更和终止按国家有关规定执行。 -/
@[legal_model, legal_non_action] inductive Art34p2Proc where
  | followNationalLifecycleRules
  deriving DecidableEq, Repr

@[legal_model] def art34p2Scope : LegalModel (List Art34p2Proc) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_029", "2022-04-20"⟩ (.ordinary 34) "2"
    "职业培训机构的设立、变更和终止，按照国家有关规定执行。").literalModel
    "职业培训机构的设立、变更和终止按照国家有关规定执行。"
    "对应第34条第2款。"
    [.followNationalLifecycleRules]

@[legal_model] def art34p2Mapping : LegalModel.EnumerationMapping art34p2Scope :=
  art34p2Scope.mapSingle "职业培训机构的设立、变更和终止，按照国家有关规定执行"

@[norm_projection] def art34p2Projection : LegalModel.EnumerationProjection art34p2Scope :=
  art34p2Mapping.statement .procedure "职业培训机构"
    (decode := art34p2Mapping.decodeWrapped "职业培训机构的")

/-- 第37条第1款：国家建立符合职业教育特点的考试招生制度。 -/
@[legal_model, legal_non_action] inductive Art37p1Proc where
  | establishVocationalAdmissionsSystem
  deriving DecidableEq, Repr

@[legal_model] def art37p1Scope : LegalModel (List Art37p1Proc) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_029", "2022-04-20"⟩ (.ordinary 37) "1"
    "国家建立符合职业教育特点的考试招生制度。").literalModel
    "国家建立符合职业教育特点的考试招生制度。"
    "对应第37条第1款。"
    [.establishVocationalAdmissionsSystem]

@[legal_model] def art37p1Mapping : LegalModel.EnumerationMapping art37p1Scope :=
  art37p1Scope.mapSingle "国家建立符合职业教育特点的考试招生制度"

@[norm_projection] def art37p1Projection : LegalModel.EnumerationProjection art37p1Scope :=
  art37p1Mapping.statement .procedure "国家"
    (decode := art37p1Mapping.decodeWrapped "国家")

/-- 第37条第2款：中等职业学校贯通招生和培养许可。 -/
@[legal_model, legal_non_action] inductive Art37p2Perm where
  | runIntegratedAdmissionAndTraining
  deriving DecidableEq, Repr

@[legal_model] def art37p2Scope : LegalModel (List Art37p2Perm) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_029", "2022-04-20"⟩ (.ordinary 37) "2"
    "中等职业学校可以按照国家有关规定，在有关专业实行与高等职业学校教育的贯通招生和培养。").literalModel
    "中等职业学校可按规定在有关专业实行与高等职业学校教育的贯通招生和培养。"
    "对应第37条第2款。"
    [.runIntegratedAdmissionAndTraining]

@[legal_model] def art37p2Mapping : LegalModel.EnumerationMapping art37p2Scope :=
  art37p2Scope.mapSingle "中等职业学校可以按照国家有关规定，在有关专业实行与高等职业学校教育的贯通招生和培养"

@[norm_projection] def art37p2Projection : LegalModel.EnumerationProjection art37p2Scope :=
  art37p2Mapping.statement .permission "中等职业学校"
    (decode := art37p2Mapping.decodeWrapped "中等职业学校可以按照国家有关规定，")
    (prerequisites := ["按照国家有关规定"])

/-- 第37条第3款：高职文化素质与职业技能结合招考及突出贡献人才破格录取。 -/
@[legal_model, legal_non_action] inductive Art37p3Perm where
  | combinedAssessmentAndExceptionalAdmission
  deriving DecidableEq, Repr

@[legal_model] def art37p3Scope : LegalModel (List Art37p3Perm) :=
  ⟨exceptionalAdmission.reading, [.combinedAssessmentAndExceptionalAdmission]⟩

@[legal_model] def art37p3Mapping : LegalModel.EnumerationMapping art37p3Scope :=
  art37p3Scope.mapSingle "高等职业学校可以按照国家有关规定，采取文化素质与职业技能相结合的考核方式招收学生；对有突出贡献的技术技能人才，经考核合格，可以破格录取"

@[norm_projection] def art37p3Projection : LegalModel.EnumerationProjection art37p3Scope :=
  art37p3Mapping.statement .permission "高等职业学校"
    (decode := art37p3Mapping.decodeWrapped "高等职业学校可以按照国家有关规定，")
    (prerequisites := ["按照国家有关规定"])

/-- 第37条第4款：省级以上教育行政部门会同有关部门建立统一招生平台义务。 -/
@[legal_model, legal_non_action] inductive Art37p4Duty where
  | buildUnifiedVocationalAdmissionsPlatform
  deriving DecidableEq, Repr

@[legal_model] def art37p4Scope : LegalModel (List Art37p4Duty) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_029", "2022-04-20"⟩ (.ordinary 37) "4"
    "省级以上人民政府教育行政部门会同同级人民政府有关部门建立职业教育统一招生平台，汇总发布实施职业教育的学校及其专业设置、招生情况等信息，提供查询、报考等服务。").literalModel
    "省级以上政府教育行政部门会同有关部门建立统一招生平台并提供信息与报考服务。"
    "对应第37条第4款。"
    [.buildUnifiedVocationalAdmissionsPlatform]

@[legal_model] def art37p4Mapping : LegalModel.EnumerationMapping art37p4Scope :=
  art37p4Scope.mapSingle "省级以上人民政府教育行政部门会同同级人民政府有关部门建立职业教育统一招生平台，汇总发布实施职业教育的学校及其专业设置、招生情况等信息，提供查询、报考等服务"

@[norm_projection] def art37p4Projection : LegalModel.EnumerationProjection art37p4Scope :=
  art37p4Mapping.statement .duty "省级以上人民政府教育行政部门会同同级人民政府有关部门"
    (decode := art37p4Mapping.decodeWrapped "省级以上人民政府教育行政部门会同同级人民政府有关部门")

/-- 第40条第1款：职业学校和培训机构注重产教融合实行校企合作义务。 -/
@[legal_model, legal_non_action] inductive Art40p1Duty where
  | integrateIndustryAndSchoolEnterpriseCooperation
  deriving DecidableEq, Repr

@[legal_model] def art40p1Scope : LegalModel (List Art40p1Duty) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_029", "2022-04-20"⟩ (.ordinary 40) "1"
    "职业学校、职业培训机构实施职业教育应当注重产教融合，实行校企合作。").literalModel
    "职业学校、职业培训机构实施职业教育应当注重产教融合、实行校企合作。"
    "对应第40条第1款。"
    [.integrateIndustryAndSchoolEnterpriseCooperation]

@[legal_model] def art40p1Mapping : LegalModel.EnumerationMapping art40p1Scope :=
  art40p1Scope.mapSingle "职业学校、职业培训机构实施职业教育应当注重产教融合，实行校企合作"

@[norm_projection] def art40p1Projection : LegalModel.EnumerationProjection art40p1Scope :=
  art40p1Mapping.statement .duty "职业学校、职业培训机构"
    (decode := art40p1Mapping.decodeWrapped "职业学校、职业培训机构")

/-- 第40条第2款：通过共同办学、职教集团、订单培养等多种形式合作许可。 -/
@[legal_model, legal_non_action] inductive Art40p2Perm where
  | cooperateInDiverseForms
  deriving DecidableEq, Repr

@[legal_model] def art40p2Scope : LegalModel (List Art40p2Perm) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_029", "2022-04-20"⟩ (.ordinary 40) "2"
    "职业学校、职业培训机构可以通过与行业组织、企业、事业单位等共同举办职业教育机构、组建职业教育集团、开展订单培养等多种形式进行合作。").literalModel
    "职业学校、职业培训机构可通过共同办学、职教集团、订单培养等形式合作。"
    "对应第40条第2款。"
    [.cooperateInDiverseForms]

@[legal_model] def art40p2Mapping : LegalModel.EnumerationMapping art40p2Scope :=
  art40p2Scope.mapSingle "职业学校、职业培训机构可以通过与行业组织、企业、事业单位等共同举办职业教育机构、组建职业教育集团、开展订单培养等多种形式进行合作"

@[norm_projection] def art40p2Projection : LegalModel.EnumerationProjection art40p2Scope :=
  art40p2Mapping.statement .permission "职业学校、职业培训机构"
    (decode := art40p2Mapping.decodeWrapped "职业学校、职业培训机构可以")

/-- 第40条第3款第2句：开展合作签订协议明确权利义务（上游抽取省略第1句鼓励句）。 -/
@[legal_model, legal_non_action] inductive Art40p3Duty where
  | signCooperationAgreement
  deriving DecidableEq, Repr

/-- 第40条第3款第2句对照边界说明：法定触发条件为实际“开展合作”（参见业务模型 `agreement` 及
    `agreement_shortfall`），不以事先建立常设合作机制为额外门槛。上游抽取记录在条件字段中使用
    “与相关行业组织、企业、事业单位等建立合作机制”指代本款合作情境，本投影仅用于与该既有抽取记录
    做结构对照，不得据此将常设合作机制作为扩大或收窄法定签约义务的依据。 -/
@[legal_model] def art40p3Scope : LegalModel (List Art40p3Duty) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_029", "2022-04-20"⟩ (.ordinary 40) "3"
    "开展合作的，应当签订协议，明确双方权利义务。").literalModel
    "实际开展本款合作的应当签订协议并明确双方权利义务，不以另行建立常设合作机制为额外前提。"
    "对应第40条第3款第2句；抽取条件中的“建立合作机制”仅为对本款合作情境的简称，不构成业务函数 `agreement` 的附加门槛；受上游抽取省略第1句鼓励条款限制保留部分覆盖边界。"
    [.signCooperationAgreement]

@[legal_model] def art40p3Mapping : LegalModel.EnumerationMapping art40p3Scope :=
  art40p3Scope.mapSingle "开展合作的，应当签订协议，明确双方权利义务"

@[norm_projection] def art40p3Projection : LegalModel.EnumerationProjection art40p3Scope :=
  art40p3Mapping.statement .duty "职业学校"
    (prerequisites := ["与相关行业组织、企业、事业单位等建立合作机制"])

/-- 第40条第3款第1句词项映射：补全上游抽取省略鼓励合作句之完整原文映射。 -/
@[legal_model, legal_non_action] inductive Art40p3Encourage where
  | encourageSchoolIndustryCooperationMechanism
  deriving DecidableEq, Repr

@[legal_model] def art40p3EncourageScope : LegalModel (List Art40p3Encourage) :=
  ⟨agreement.reading, [.encourageSchoolIndustryCooperationMechanism]⟩

@[legal_model] def art40p3EncourageMapping : LegalModel.EnumerationMapping art40p3EncourageScope :=
  art40p3EncourageScope.mapSingle "国家鼓励职业学校在招生就业、人才培养方案制定、师资队伍建设、专业规划、课程设置、教材开发、教学设计、教学实施、质量评价、科学研究、技术服务、科技成果转化以及技术技能创新平台、专业化技术转移机构、实习实训基地建设等方面，与相关行业组织、企业、事业单位等建立合作机制"

/-- 第50条第1款第1句：国家鼓励企事业单位安排实习岗位接纳学生实习。 -/
@[legal_model, legal_non_action] inductive Art50p1Purpose where
  | encourageInternshipHosts
  deriving DecidableEq, Repr

@[legal_model] def art50p1PurposeScope : LegalModel (List Art50p1Purpose) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_029", "2022-04-20"⟩ (.ordinary 50) "1"
    "国家鼓励企业、事业单位安排实习岗位，接纳职业学校和职业培训机构的学生实习。").literalModel
    "国家鼓励企事业单位安排实习岗位并接纳学生实习。"
    "对应第50条第1款第1句。"
    [.encourageInternshipHosts]

@[legal_model] def art50p1PurposeMapping : LegalModel.EnumerationMapping art50p1PurposeScope :=
  art50p1PurposeScope.mapSingle "国家鼓励企业、事业单位安排实习岗位，接纳职业学校和职业培训机构的学生实习"

@[norm_projection] def art50p1PurposeProjection : LegalModel.EnumerationProjection art50p1PurposeScope :=
  art50p1PurposeMapping.statement .purpose "国家"
    (decode := art50p1PurposeMapping.decodeWrapped "国家")

/-- 第50条第1款第2句：接纳实习单位保障实习生权利及上岗实习签约付酬义务。 -/
@[legal_model, legal_non_action] inductive Art50p1Duty where
  | protectInternRightsAndRemunerate
  deriving DecidableEq, Repr

@[legal_model] def art50p1DutyScope : LegalModel (List Art50p1Duty) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_029", "2022-04-20"⟩ (.ordinary 50) "1"
    "接纳实习的单位应当保障学生在实习期间按照规定享受休息休假、获得劳动安全卫生保护、参加相关保险、接受职业技能指导等权利；对上岗实习的，应当签订实习协议，给予适当的劳动报酬。").literalModel
    "接纳实习单位应当保障学生实习权利并对上岗实习签订协议给予适当劳动报酬。"
    "对应第50条第1款第2句。"
    [.protectInternRightsAndRemunerate]

@[legal_model] def art50p1DutyMapping : LegalModel.EnumerationMapping art50p1DutyScope :=
  art50p1DutyScope.mapSingle "接纳实习的单位应当保障学生在实习期间按照规定享受休息休假、获得劳动安全卫生保护、参加相关保险、接受职业技能指导等权利；对上岗实习的，应当签订实习协议，给予适当的劳动报酬"

@[norm_projection] def art50p1DutyProjection : LegalModel.EnumerationProjection art50p1DutyScope :=
  art50p1DutyMapping.statement .duty "接纳实习的单位"
    (decode := art50p1DutyMapping.decodeWrapped "接纳实习的单位应当")
    (prerequisites := ["接纳学生实习"])
    (proceduralTiming := some "实习期间")

/-- 第50条第2款前段：职业学校和培训机构加强指导、安全教育与岗位协商义务。 -/
@[legal_model, legal_non_action] inductive Art50p2Guide where
  | guideAndMatchInternships
  deriving DecidableEq, Repr

@[legal_model] def art50p2GuideScope : LegalModel (List Art50p2Guide) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_029", "2022-04-20"⟩ (.ordinary 50) "2"
    "职业学校和职业培训机构应当加强对实习实训学生的指导，加强安全生产教育，协商实习单位安排与学生所学专业相匹配的岗位，明确实习实训内容和标准").literalModel
    "职业学校和培训机构应当加强指导和安全教育并协商安排专业匹配岗位。"
    "对应第50条第2款前段。"
    [.guideAndMatchInternships]

@[legal_model] def art50p2GuideMapping : LegalModel.EnumerationMapping art50p2GuideScope :=
  art50p2GuideScope.mapSingle "职业学校和职业培训机构应当加强对实习实训学生的指导，加强安全生产教育，协商实习单位安排与学生所学专业相匹配的岗位，明确实习实训内容和标准"

@[norm_projection] def art50p2GuideProjection : LegalModel.EnumerationProjection art50p2GuideScope :=
  art50p2GuideMapping.statement .duty "职业学校和职业培训机构"
    (decode := art50p2GuideMapping.decodeWrapped "职业学校和职业培训机构应当")

/-- 第50条第2款后段：不得安排无关实习或违规经中介通道组织管理实习实训。 -/
@[legal_model, legal_non_action] inductive Art50p2Ban where
  | forbidUnrelatedOrIntermediaryPlacement
  deriving DecidableEq, Repr

@[legal_model] def art50p2BanScope : LegalModel (List Art50p2Ban) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_029", "2022-04-20"⟩ (.ordinary 50) "2"
    "不得安排学生从事与所学专业无关的实习实训，不得违反相关规定通过人力资源服务机构、劳务派遣单位，或者通过非法从事人力资源服务、劳务派遣业务的单位或个人组织、安排、管理学生实习实训。").literalModel
    "禁止安排与专业无关的实习实训及违规通过中介通道组织安排管理实习实训。"
    "对应第50条第2款后段。"
    [.forbidUnrelatedOrIntermediaryPlacement]

@[legal_model] def art50p2BanMapping : LegalModel.EnumerationMapping art50p2BanScope :=
  art50p2BanScope.mapSingle "不得安排学生从事与所学专业无关的实习实训，不得违反相关规定通过人力资源服务机构、劳务派遣单位，或者通过非法从事人力资源服务、劳务派遣业务的单位或个人组织、安排、管理学生实习实训"

@[norm_projection] def art50p2BanProjection : LegalModel.EnumerationProjection art50p2BanScope :=
  art50p2BanMapping.statement .prohibition "职业学校和职业培训机构"

/-- 第53条第1款：职业学校学生享有平等升学就业职业发展机会。 -/
@[legal_model, legal_non_action] inductive Art53p1Right where
  | equalAdvancementAndEmploymentOpportunity
  deriving DecidableEq, Repr

@[legal_model] def art53p1Scope : LegalModel (List Art53p1Right) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_029", "2022-04-20"⟩ (.ordinary 53) "1"
    "职业学校学生在升学、就业、职业发展等方面与同层次普通学校学生享有平等机会。").literalModel
    "职业学校学生在升学就业职业发展方面与同层次普通学校学生享有平等机会。"
    "对应第53条第1款。"
    [.equalAdvancementAndEmploymentOpportunity]

@[legal_model] def art53p1Mapping : LegalModel.EnumerationMapping art53p1Scope :=
  art53p1Scope.mapSingle "职业学校学生在升学、就业、职业发展等方面与同层次普通学校学生享有平等机会"

@[norm_projection] def art53p1Projection : LegalModel.EnumerationProjection art53p1Scope :=
  art53p1Mapping.statement .right "职业学校学生"
    (decode := art53p1Mapping.decodeWrapped "职业学校学生")

/-- 第53条第2款：高职及实施职教普通高校专招职业学校毕业生义务。 -/
@[legal_model, legal_non_action] inductive Art53p2Duty where
  | dedicateQuotaOrSeparateExamForVocationalGrads
  deriving DecidableEq, Repr

@[legal_model] def art53p2Scope : LegalModel (List Art53p2Duty) :=
  ⟨dedicatedAdmission.reading, [.dedicateQuotaOrSeparateExamForVocationalGrads]⟩

@[legal_model] def art53p2Mapping : LegalModel.EnumerationMapping art53p2Scope :=
  art53p2Scope.mapSingle "高等职业学校和实施职业教育的普通高等学校应当在招生计划中确定相应比例或者采取单独考试办法，专门招收职业学校毕业生"

@[norm_projection] def art53p2Projection : LegalModel.EnumerationProjection art53p2Scope :=
  art53p2Mapping.statement .duty "高等职业学校和实施职业教育的普通高等学校"
    (decode := art53p2Mapping.decodeWrapped "高等职业学校和实施职业教育的普通高等学校应当")

/-- 第53条第3款第1句：各级人民政府创造公平就业环境义务。 -/
@[legal_model, legal_non_action] inductive Art53p3Env where
  | fosterFairEmploymentEnvironment
  deriving DecidableEq, Repr

@[legal_model] def art53p3EnvScope : LegalModel (List Art53p3Env) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_029", "2022-04-20"⟩ (.ordinary 53) "3"
    "各级人民政府应当创造公平就业环境。").literalModel
    "各级人民政府应当创造公平就业环境。"
    "对应第53条第3款第1句。"
    [.fosterFairEmploymentEnvironment]

@[legal_model] def art53p3EnvMapping : LegalModel.EnumerationMapping art53p3EnvScope :=
  art53p3EnvScope.mapSingle "各级人民政府应当创造公平就业环境"

@[norm_projection] def art53p3EnvProjection : LegalModel.EnumerationProjection art53p3EnvScope :=
  art53p3EnvMapping.statement .duty "各级人民政府"
    (decode := art53p3EnvMapping.decodeWrapped "各级人民政府应当")

/-- 第53条第3款第2句：用人单位不得设置妨碍平等就业的报考录用聘用条件。 -/
@[legal_model, legal_non_action] inductive Art53p3Ban where
  | forbidDiscriminatoryHiringConditions
  deriving DecidableEq, Repr

@[legal_model] def art53p3BanScope : LegalModel (List Art53p3Ban) :=
  ⟨conditions.reading, [.forbidDiscriminatoryHiringConditions]⟩

@[legal_model] def art53p3BanMapping : LegalModel.EnumerationMapping art53p3BanScope :=
  art53p3BanScope.mapSingle "用人单位不得设置妨碍职业学校毕业生平等就业、公平竞争的报考、录用、聘用条件"

@[norm_projection] def art53p3BanProjection : LegalModel.EnumerationProjection art53p3BanScope :=
  art53p3BanMapping.statement .prohibition "用人单位"
    (decode := art53p3BanMapping.decodeWrapped "用人单位")

/-- 第53条第3款第3句：机关事业单位国企招录技术技能岗位明确技能要求义务。 -/
@[legal_model, legal_non_action] inductive Art53p3Skill where
  | prioritizeTechnicalSkillInPublicRecruiting
  deriving DecidableEq, Repr

@[legal_model] def art53p3SkillScope : LegalModel (List Art53p3Skill) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_029", "2022-04-20"⟩ (.ordinary 53) "3"
    "机关、事业单位、国有企业在招录、招聘技术技能岗位人员时，应当明确技术技能要求，将技术技能水平作为录用、聘用的重要条件。").literalModel
    "机关事业单位和国有企业招录技术技能岗位应当明确并将技术技能水平作为重要条件。"
    "对应第53条第3款第3句。"
    [.prioritizeTechnicalSkillInPublicRecruiting]

@[legal_model] def art53p3SkillMapping : LegalModel.EnumerationMapping art53p3SkillScope :=
  art53p3SkillScope.mapSingle "机关、事业单位、国有企业在招录、招聘技术技能岗位人员时，应当明确技术技能要求，将技术技能水平作为录用、聘用的重要条件"

@[norm_projection] def art53p3SkillProjection : LegalModel.EnumerationProjection art53p3SkillScope :=
  art53p3SkillMapping.statement .duty "机关、事业单位、国有企业"
    (decode := art53p3SkillMapping.decodeWrapped "机关、事业单位、国有企业")
    (prerequisites := ["招录、招聘技术技能岗位人员"])

/-- 第53条第3款第4句：事业单位公开招聘有技能等级要求岗位可适当降低学历要求。 -/
@[legal_model, legal_non_action] inductive Art53p3Lower where
  | lowerDegreeRequirementForSkilledPosts
  deriving DecidableEq, Repr

@[legal_model] def art53p3LowerScope : LegalModel (List Art53p3Lower) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_029", "2022-04-20"⟩ (.ordinary 53) "3"
    "事业单位公开招聘中有职业技能等级要求的岗位，可以适当降低学历要求。").literalModel
    "事业单位公开招聘中有职业技能等级要求的岗位可以适当降低学历要求。"
    "对应第53条第3款第4句。"
    [.lowerDegreeRequirementForSkilledPosts]

@[legal_model] def art53p3LowerMapping : LegalModel.EnumerationMapping art53p3LowerScope :=
  art53p3LowerScope.mapSingle "事业单位公开招聘中有职业技能等级要求的岗位，可以适当降低学历要求"

@[norm_projection] def art53p3LowerProjection : LegalModel.EnumerationProjection art53p3LowerScope :=
  art53p3LowerMapping.statement .permission "事业单位"
    (decode := art53p3LowerMapping.decodeWrapped "事业单位")
    (prerequisites := ["公开招聘中有职业技能等级要求的岗位"])

/-- 第58条第1款第1句：企业按工资总额一定比例提取和使用职工教育经费义务。 -/
@[legal_model, legal_non_action] inductive Art58p1Draw where
  | allocateAndUseEducationFundsByPayroll
  deriving DecidableEq, Repr

@[legal_model] def art58p1DrawScope : LegalModel (List Art58p1Draw) :=
  ⟨payrollStandard.reading, [.allocateAndUseEducationFundsByPayroll]⟩

@[legal_model] def art58p1DrawMapping : LegalModel.EnumerationMapping art58p1DrawScope :=
  art58p1DrawScope.mapSingle "企业应当根据国务院规定的标准，按照职工工资总额一定比例提取和使用职工教育经费"

@[norm_projection] def art58p1DrawProjection : LegalModel.EnumerationProjection art58p1DrawScope :=
  art58p1DrawMapping.statement .duty "企业"
    (decode := art58p1DrawMapping.decodeWrapped "企业应当")
    (quantityConstraint := some "一定比例")

/-- 第58条第1款第2句：职工教育经费合理用途及一线职工占比要求。 -/
@[legal_model, legal_non_action] inductive Art58p1Use where
  | useForReasonablePurposesAndFrontlineRatio
  deriving DecidableEq, Repr

@[legal_model] def art58p1UseScope : LegalModel (List Art58p1Use) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_029", "2022-04-20"⟩ (.ordinary 58) "1"
    "职工教育经费可以用于举办职业教育机构、对本单位的职工和准备招用人员进行职业教育等合理用途，其中用于企业一线职工职业教育的经费应当达到国家规定的比例。").literalModel
    "职工教育经费可用于合理用途且一线职工职业教育经费占比须达到国家规定比例。"
    "对应第58条第1款第2句。"
    [.useForReasonablePurposesAndFrontlineRatio]

@[legal_model] def art58p1UseMapping : LegalModel.EnumerationMapping art58p1UseScope :=
  art58p1UseScope.mapSingle "职工教育经费可以用于举办职业教育机构、对本单位的职工和准备招用人员进行职业教育等合理用途，其中用于企业一线职工职业教育的经费应当达到国家规定的比例"

@[norm_projection] def art58p1UseProjection : LegalModel.EnumerationProjection art58p1UseScope :=
  art58p1UseMapping.statement .permission "企业"
    (quantityConstraint := some "国家规定的比例")

/-- 第58条第1款第3句：用人单位安排职工接受职业教育期间支付工资保障待遇义务。 -/
@[legal_model, legal_non_action] inductive Art58p1Wage where
  | payWagesDuringVocationalEducation
  deriving DecidableEq, Repr

@[legal_model] def art58p1WageScope : LegalModel (List Art58p1Wage) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_029", "2022-04-20"⟩ (.ordinary 58) "1"
    "用人单位安排职工到职业学校或者职业培训机构接受职业教育的，应当在其接受职业教育期间依法支付工资，保障相关待遇。").literalModel
    "用人单位安排职工接受职业教育期间应当依法支付工资并保障相关待遇。"
    "对应第58条第1款第3句。"
    [.payWagesDuringVocationalEducation]

@[legal_model] def art58p1WageMapping : LegalModel.EnumerationMapping art58p1WageScope :=
  art58p1WageScope.mapSingle "用人单位安排职工到职业学校或者职业培训机构接受职业教育的，应当在其接受职业教育期间依法支付工资，保障相关待遇"

@[norm_projection] def art58p1WageProjection : LegalModel.EnumerationProjection art58p1WageScope :=
  art58p1WageMapping.statement .duty "用人单位"
    (decode := art58p1WageMapping.decodeWrapped "用人单位")
    (prerequisites := ["安排职工到职业学校或者职业培训机构接受职业教育"])
    (proceduralTiming := some "接受职业教育期间")

/-- 第58条第2款：产教融合实习实训基地费用参照职业学校享受用地公用事业费优惠。 -/
@[legal_model, legal_non_action] inductive Art58p2Base where
  | enjoyLandAndUtilityPreferences
  deriving DecidableEq, Repr

@[legal_model] def art58p2Scope : LegalModel (List Art58p2Base) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_029", "2022-04-20"⟩ (.ordinary 58) "2"
    "企业设立具备生产与教学功能的产教融合实习实训基地所发生的费用，可以参照职业学校享受相应的用地、公用事业费等优惠。").literalModel
    "企业设立产教融合实习实训基地所发生的费用可参照职业学校享受用地公用事业费优惠。"
    "对应第58条第2款。"
    [.enjoyLandAndUtilityPreferences]

@[legal_model] def art58p2Mapping : LegalModel.EnumerationMapping art58p2Scope :=
  art58p2Scope.mapSingle "企业设立具备生产与教学功能的产教融合实习实训基地所发生的费用，可以参照职业学校享受相应的用地、公用事业费等优惠"

@[norm_projection] def art58p2Projection : LegalModel.EnumerationProjection art58p2Scope :=
  art58p2Mapping.statement .permission "企业"
    (decode := art58p2Mapping.decodeWrapped "企业")
    (prerequisites := ["设立具备生产与教学功能的产教融合实习实训基地"])

/-- 第66条第1款：接纳实习单位侵害学生实习权利的法律责任。 -/
@[legal_model, legal_non_action] inductive Art66p1Liability where
  | bearHostInfringementLiability
  deriving DecidableEq, Repr

@[legal_model] def art66p1Scope : LegalModel (List Art66p1Liability) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_029", "2022-04-20"⟩ (.ordinary 66) "1"
    "接纳职业学校和职业培训机构学生实习的单位违反本法规定，侵害学生休息休假、获得劳动安全卫生保护、参加相关保险、接受职业技能指导等权利的，依法承担相应的法律责任。").literalModel
    "接纳实习单位侵害学生实习权利的依法承担相应法律责任。"
    "对应第66条第1款。"
    [.bearHostInfringementLiability]

@[legal_model] def art66p1Mapping : LegalModel.EnumerationMapping art66p1Scope :=
  art66p1Scope.mapSingle "接纳职业学校和职业培训机构学生实习的单位违反本法规定，侵害学生休息休假、获得劳动安全卫生保护、参加相关保险、接受职业技能指导等权利的，依法承担相应的法律责任"

@[norm_projection] def art66p1Projection : LegalModel.EnumerationProjection art66p1Scope :=
  art66p1Mapping.statement .penalty "接纳职业学校和职业培训机构学生实习的单位"
    (decode := art66p1Mapping.decodeWrapped "接纳职业学校和职业培训机构学生实习的单位违反本法规定，侵害学生休息休假、获得劳动安全卫生保护、参加相关保险、接受职业技能指导等权利的，")
    (prerequisites := ["违反本法规定，侵害学生休息休假、获得劳动安全卫生保护、参加相关保险、接受职业技能指导等权利"])

/-- 第66条第2款：职业学校和培训机构违规经中介组织实习实训的行政处罚。 -/
@[legal_model, legal_non_action] inductive Art66p2Penalty where
  | fineSchoolOrTrainingProvider
  deriving DecidableEq, Repr

@[legal_model] def art66p2Scope : LegalModel (List Art66p2Penalty) :=
  ⟨fineRange.reading, [.fineSchoolOrTrainingProvider]⟩

@[legal_model] def art66p2Mapping : LegalModel.EnumerationMapping art66p2Scope :=
  art66p2Scope.mapSingle "职业学校、职业培训机构违反本法规定，通过人力资源服务机构、劳务派遣单位或者非法从事人力资源服务、劳务派遣业务的单位或个人组织、安排、管理学生实习实训的，由教育行政部门、人力资源社会保障行政部门或者其他有关部门责令改正，没收违法所得，并处违法所得一倍以上五倍以下的罚款；违法所得不足一万元的，按一万元计算"

@[norm_projection] def art66p2Projection : LegalModel.EnumerationProjection art66p2Scope :=
  art66p2Mapping.statement .penalty "职业学校、职业培训机构"
    (decode := art66p2Mapping.decodeWrapped "职业学校、职业培训机构违反本法规定，通过人力资源服务机构、劳务派遣单位或者非法从事人力资源服务、劳务派遣业务的单位或个人组织、安排、管理学生实习实训的，")
    (prerequisites := ["违反本法规定，通过人力资源服务机构、劳务派遣单位或者非法从事人力资源服务、劳务派遣业务的单位或个人组织、安排、管理学生实习实训"])
    (quantityConstraint := some "违法所得一倍以上五倍以下的罚款；违法所得不足一万元的，按一万元计算")

/-- 第66条第3款：前款中介及非法从事人力资源服务劳务派遣主体的行政处罚。 -/
@[legal_model, legal_non_action] inductive Art66p3Penalty where
  | fineIntermediaryOrIllegalAgency
  deriving DecidableEq, Repr

@[legal_model] def art66p3Scope : LegalModel (List Art66p3Penalty) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_029", "2022-04-20"⟩ (.ordinary 66) "3"
    "对前款规定的人力资源服务机构、劳务派遣单位或者非法从事人力资源服务、劳务派遣业务的单位或个人，由人力资源社会保障行政部门或者其他有关部门责令改正，没收违法所得，并处违法所得一倍以上五倍以下的罚款；违法所得不足一万元的，按一万元计算。").literalModel
    "对前款中介及非法机构责令改正、没收违法所得并处一倍以上五倍以下罚款。"
    "对应第66条第3款。"
    [.fineIntermediaryOrIllegalAgency]

@[legal_model] def art66p3Mapping : LegalModel.EnumerationMapping art66p3Scope :=
  art66p3Scope.mapSingle "对前款规定的人力资源服务机构、劳务派遣单位或者非法从事人力资源服务、劳务派遣业务的单位或个人，由人力资源社会保障行政部门或者其他有关部门责令改正，没收违法所得，并处违法所得一倍以上五倍以下的罚款；违法所得不足一万元的，按一万元计算"

@[norm_projection] def art66p3Projection : LegalModel.EnumerationProjection art66p3Scope :=
  art66p3Mapping.statement .penalty "人力资源服务机构、劳务派遣单位或者非法从事人力资源服务、劳务派遣业务的单位或个人"
    (decode := art66p3Mapping.decodeWrapped "对前款规定的人力资源服务机构、劳务派遣单位或者非法从事人力资源服务、劳务派遣业务的单位或个人，")
    (prerequisites := ["对前款规定的人力资源服务机构、劳务派遣单位或者非法从事人力资源服务、劳务派遣业务的单位或个人"])
    (quantityConstraint := some "违法所得一倍以上五倍以下的罚款；违法所得不足一万元的，按一万元计算")

end CnLaw.Semantics.VocationalEducation.SchoolEnterprise
