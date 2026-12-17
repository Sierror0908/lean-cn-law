import CnLaw.Semantics.Shared.ActionVocabulary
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
  ⟨{ source := ⟨⟨.registered "cn_04_029", "2022-05-01", 33, "1"⟩,
        "职业学校的设立，应当符合下列基本条件："⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_04_029", "2022-05-01", 33, "1.1"⟩,
        "（一）有组织机构和章程；"⟩, .relatedProvision, "第1项整体核定。"⟩,
       ⟨⟨⟨.registered "cn_04_029", "2022-05-01", 33, "1.2"⟩,
        "（二）有合格的教师和管理人员；"⟩, .relatedProvision, "第2项整体核定。"⟩,
       ⟨⟨⟨.registered "cn_04_029", "2022-05-01", 33, "1.3"⟩,
        "（三）有与所实施职业教育相适应、符合规定标准和安全要求的教学及实习实训场所、设施、设备以及课程体系、教育教学资源等；"⟩, .relatedProvision, "第3项整体核定。"⟩,
       ⟨⟨⟨.registered "cn_04_029", "2022-05-01", 33, "1.4"⟩,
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
  ⟨{ source := ⟨⟨.registered "cn_04_029", "2022-05-01", 34, "1"⟩,
        "职业培训机构的设立，应当符合下列基本条件："⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_04_029", "2022-05-01", 34, "1.1"⟩,
        "（一）有组织机构和管理制度；"⟩, .relatedProvision, "第1项整体核定。"⟩,
       ⟨⟨⟨.registered "cn_04_029", "2022-05-01", 34, "1.2"⟩,
        "（二）有与培训任务相适应的课程体系、教师或者其他授课人员、管理人员；"⟩, .relatedProvision, "第2项整体核定。"⟩,
       ⟨⟨⟨.registered "cn_04_029", "2022-05-01", 34, "1.3"⟩,
        "（三）有与培训任务相适应、符合安全要求的场所、设施、设备；"⟩, .relatedProvision, "第3项整体核定。"⟩,
       ⟨⟨⟨.registered "cn_04_029", "2022-05-01", 34, "1.4"⟩,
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
  ⟨{ source := ⟨⟨.registered "cn_04_029", "2022-05-01", 33, "2"⟩,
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
  ⟨{ source := ⟨⟨.registered "cn_04_029", "2022-05-01", 33, "3"⟩,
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
  ⟨{ source := ⟨⟨.registered "cn_04_029", "2022-05-01", 37, "3"⟩,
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
  ⟨{ source := ⟨⟨.registered "cn_04_029", "2022-05-01", 40, "3"⟩,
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
  ⟨{ source := ⟨⟨.registered "cn_04_029", "2022-05-01", 53, "2"⟩,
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
  ⟨{ source := ⟨⟨.registered "cn_04_029", "2022-05-01", 53, "3"⟩,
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
  ⟨{ source := ⟨⟨.registered "cn_04_029", "2022-05-01", 50, "2"⟩,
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
  ⟨{ source := ⟨⟨.registered "cn_04_029", "2022-05-01", 50, "2"⟩,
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
  ⟨{ source := ⟨⟨.registered "cn_04_029", "2022-05-01", 50, "2"⟩,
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
  ⟨{ source := ⟨⟨.registered "cn_04_029", "2022-05-01", 66, "2"⟩,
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
  ⟨{ source := ⟨⟨.registered "cn_04_029", "2022-05-01", 58, "1"⟩,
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
  ⟨{ source := ⟨⟨.registered "cn_04_029", "2022-05-01", 58, "1"⟩,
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
  ⟨{ source := ⟨⟨.registered "cn_04_029", "2022-05-01", 58, "1"⟩,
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

end CnLaw.Semantics.VocationalEducation.SchoolEnterprise
