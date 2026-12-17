import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国学前教育法》第25、26、29至31条 配套园建设、法人登记与变更终止
2024-11-08 通过，2025-06-01 施行，2026-12-16 核对。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2025/art_f87d2d6e02044a51a8298ef377cbe81b.html
-/

namespace CnLaw.Semantics.Administrative.Preschool.FacilitiesLicensing
open CnLaw CnLaw.Organization

@[legal_auxiliary "仅刻画三值否定何时为真"]
private theorem neg (x : FactStatus) : x.not = .established ↔ x = .negated := by
  cases x <;> decide

@[legal_auxiliary "仅刻画三值析取何时为真"]
private theorem either (x y : FactStatus) :
    x.or y = .established ↔ x = .established ∨ y = .established := by
  cases x <;> cases y <;> decide

/-- 县级以上地方政府的规划和用地义务。覆盖率是否合理应结合当地实际判断。 -/
@[legal_model] structure Layout where
  countyPlan : FactStatus
  unifiedPlan : FactStatus
  lawfulNonprofitLand : FactStatus
  unauthorizedChange : FactStatus
  appropriateCoverage : FactStatus

@[legal_model] def planning : LegalModel (Layout → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_080", "2025-06-01", 25, "1"⟩,
        "县级以上地方人民政府应当以县级行政区划为单位制定幼儿园布局规划，将普惠性幼儿园建设纳入城乡公共管理和公共服务设施统一规划，并按照非营利性教育用地性质依法以划拨等方式供地，不得擅自改变用途。"⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_04_080", "2025-06-01", 25, "2"⟩,
        "县级以上地方人民政府应当按照国家有关规定，结合本地实际，在幼儿园布局规划中合理确定普惠性幼儿园覆盖率。"⟩, .relatedProvision, "覆盖率在布局规划内合理确定。"⟩]
     conclusion := "以县为布局规划单位，纳入统一规划，依法按非营利性教育用地供地，未擅自改用途，合理确定普惠覆盖率。"
     scopeNote := "供地可依法采用划拨等方式。不预设覆盖率数值或把未经查明的用途变动认作擅自改变。"
     externalFacts := ["县域布局及统一规划、供地性质和方式、擅自改变用途、覆盖率确定的合规性。"] },
   fun l => l.countyPlan.and (l.unifiedPlan.and (l.lawfulNonprofitLand.and
     (l.unauthorizedChange.not.and l.appropriateCoverage)))⟩

theorem planning_iff (l : Layout) :
    planning.expected l = .established ↔
      l.countyPlan = .established ∧ l.unifiedPlan = .established ∧
      l.lawfulNonprofitLand = .established ∧ l.unauthorizedChange = .negated ∧
      l.appropriateCoverage = .established := by
  simp only [planning, FactStatus.and_eq_established_iff, neg]

theorem use_change_matters (x : FactStatus) :
    planning.expected ⟨.established, .established, .established, x, .established⟩ = x.not := by
  cases x <;> rfl

/-- 五个节点分别以首期建设的居住区为参照，不能改用项目末期。 -/
@[legal_model] structure Milestones where
  planning : FactStatus
  design : FactStatus
  construction : FactStatus
  acceptance : FactStatus
  delivery : FactStatus

@[legal_source] def facilityText : LawSource.SourceText := ⟨⟨.registered "cn_04_080", "2025-06-01", 26, "1"⟩,
        "新建居住区等应当按照幼儿园布局规划等相关规划和标准配套建设幼儿园。配套幼儿园应当与首期建设的居住区同步规划、同步设计、同步建设、同步验收、同步交付使用。建设单位应当按照有关规定将配套幼儿园作为公共服务设施移交地方人民政府，用于举办普惠性幼儿园。"⟩

@[legal_model] def synchronizedStages : LegalModel (Milestones → FactStatus) :=
  ⟨{ source := facilityText
     methods := [.literal]
     conclusion := "配套幼儿园的五项同步要求逐项成立。"
     scopeNote := "限于确定须配建的项目。同步按规划、标准和项目记录核定，不自行规定相差多少天算同步。"
     externalFacts := ["首期建设的居住区及五个环节分别是否同步。"] },
   fun s => s.planning.and (s.design.and (s.construction.and (s.acceptance.and s.delivery)))⟩

theorem synchronization_iff (s : Milestones) :
    synchronizedStages.expected s = .established ↔
      s.planning = .established ∧ s.design = .established ∧
      s.construction = .established ∧ s.acceptance = .established ∧
      s.delivery = .established := by
  simp only [synchronizedStages, FactStatus.and_eq_established_iff]

theorem acceptance_without_delivery (x : FactStatus) :
    synchronizedStages.expected ⟨.established, .established, .established, .established, x⟩ = x := by
  cases x <;> rfl

/-- 以配建、同步、移交及用途四项共同核查第26条第一款。 -/
@[legal_model] def facility :
    LegalModel (FactStatus → Milestones → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := facilityText
     methods := [.literal]
     conclusion := "按规划标准配建并满足五同步，还须由建设单位按规定作为公共服务设施移交地方人民政府，用于举办普惠性幼儿园。"
     scopeNote := "交付使用与移交政府分开核定，不以同步验收代替移交。"
     externalFacts := ["配建符合规划和标准、五项同步、法定移交及普惠用途。"] },
   fun conforms stages transferred inclusive =>
     conforms.and ((synchronizedStages.expected stages).and (transferred.and inclusive))⟩

theorem facility_iff (c : FactStatus) (s : Milestones) (t u : FactStatus) :
    facility.expected c s t u = .established ↔
      c = .established ∧ (s.planning = .established ∧ s.design = .established ∧
        s.construction = .established ∧ s.acceptance = .established ∧
        s.delivery = .established) ∧ t = .established ∧ u = .established := by
  simp only [facility, FactStatus.and_eq_established_iff, synchronization_iff]

theorem handover_still_needed (s : Milestones) (h : synchronizedStages.expected s = .established) :
    facility.expected .established s .negated .established = .negated ∧
    facility.expected .established s .established .undetermined = .undetermined := by
  simp only [facility, h]
  exact ⟨rfl, rfl⟩

/-- 不足时另有县级政府统筹解决义务，检查该义务有无落空。 -/
@[legal_model] def unmetNeed : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_080", "2025-06-01", 26, "2"⟩,
        "现有普惠性幼儿园不能满足本区域适龄儿童入园需求的，县级人民政府应当通过新建、扩建以及利用公共设施改建等方式统筹解决。"⟩
     methods := [.literal]
     conclusion := "现有普惠性幼儿园不能满足本区域适龄儿童需求，且县政府未按要求统筹解决，才识别本项遗漏。"
     scopeNote := "新建、扩建、改建是开放的方式例示。履行情况独立于单一配套项目。"
     externalFacts := ["本区域需求缺口和县级政府是否已依法统筹解决。"] },
   fun shortage addressed => shortage.and addressed.not⟩

theorem unmet_need_iff (s a : FactStatus) :
    unmetNeed.expected s a = .established ↔ s = .established ∧ a = .negated := by
  simp only [unmetNeed, FactStatus.and_eq_established_iff, neg]

theorem project_and_region :
    facility.expected .established
      ⟨.established, .established, .established, .established, .established⟩
      .established .established = .established ∧
    unmetNeed.expected .established .negated = .established := by decide

/-- 第五项分别核定园舍、卫生室或保健室、安全设施设备和户外场地。 -/
@[legal_model] structure Conditions where
  organizationAndCharter : FactStatus
  staffing : FactStatus
  safeLocation : FactStatus
  scaleAndClassSize : FactStatus
  premises : FactStatus
  medicalRoom : FactStatus
  healthRoom : FactStatus
  safetyEquipment : FactStatus
  outdoorArea : FactStatus
  fundsAndStableSource : FactStatus
  healthEvaluation : FactStatus
  otherConditions : FactStatus

@[legal_model] def establishment : LegalModel (Conditions → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_080", "2025-06-01", 29, "1"⟩,
        "设立幼儿园，应当具备下列基本条件："⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_04_080", "2025-06-01", 29, "1.1"⟩,
        "（一）有组织机构和章程；"⟩, .relatedProvision, "组织与章程。"⟩,
       ⟨⟨⟨.registered "cn_04_080", "2025-06-01", 29, "1.2"⟩,
        "（二）有符合规定的幼儿园园长、教师、保育员、卫生保健人员、安全保卫人员和其他工作人员；"⟩, .relatedProvision, "全部人员符合规定。"⟩,
       ⟨⟨⟨.registered "cn_04_080", "2025-06-01", 29, "1.3"⟩,
        "（三）符合规定的选址要求，设置在安全区域内；"⟩, .relatedProvision, "选址与安全区域。"⟩,
       ⟨⟨⟨.registered "cn_04_080", "2025-06-01", 29, "1.4"⟩,
        "（四）符合规定的规模和班额标准；"⟩, .relatedProvision, "规模与班额。"⟩,
       ⟨⟨⟨.registered "cn_04_080", "2025-06-01", 29, "1.5"⟩,
        "（五）有符合规定的园舍、卫生室或者保健室、安全设施设备及户外场地；"⟩, .relatedProvision, "两类用房可替代，其他设施仍须具备。"⟩,
       ⟨⟨⟨.registered "cn_04_080", "2025-06-01", 29, "1.6"⟩,
        "（六）有必备的办学资金和稳定的经费来源；"⟩, .relatedProvision, "资金和来源。"⟩,
       ⟨⟨⟨.registered "cn_04_080", "2025-06-01", 29, "1.7"⟩,
        "（七）卫生评价合格；"⟩, .relatedProvision, "卫生评价。"⟩,
       ⟨⟨⟨.registered "cn_04_080", "2025-06-01", 29, "1.8"⟩,
        "（八）法律法规规定的其他条件。"⟩, .relatedProvision, "其他法定条件。"⟩]
     conclusion := "八项基本条件须同时满足。第五项的卫生室与保健室可择一，不替代第七项卫生评价。"
     scopeNote := "只查设立条件。已核无其他适用条件时第八项满足，尚未查明则待定。"
     externalFacts := ["各项均按适用规范独立核定。合并字段表示同项内全部要求达标。"] },
   fun c => c.organizationAndCharter.and (c.staffing.and (c.safeLocation.and
     (c.scaleAndClassSize.and (c.premises.and ((c.medicalRoom.or c.healthRoom).and
       (c.safetyEquipment.and (c.outdoorArea.and (c.fundsAndStableSource.and
         (c.healthEvaluation.and c.otherConditions)))))))))⟩

theorem conditions_iff (c : Conditions) :
    establishment.expected c = .established ↔
      c.organizationAndCharter = .established ∧ c.staffing = .established ∧
      c.safeLocation = .established ∧ c.scaleAndClassSize = .established ∧
      c.premises = .established ∧ (c.medicalRoom = .established ∨ c.healthRoom = .established) ∧
      c.safetyEquipment = .established ∧ c.outdoorArea = .established ∧
      c.fundsAndStableSource = .established ∧ c.healthEvaluation = .established ∧
      c.otherConditions = .established := by
  simp only [establishment, FactStatus.and_eq_established_iff, either]

theorem room_alternatives (c : Conditions) (x y : FactStatus) :
    establishment.expected {c with medicalRoom := .established, healthRoom := x} =
      establishment.expected {c with medicalRoom := y, healthRoom := .established} := by
  cases y <;> rfl

theorem room_cannot_replace_evaluation (x : FactStatus) :
    establishment.expected ⟨.established, .established, .established, .established,
      .established, .negated, .established, .established, .established,
      .established, x, .established⟩ = x := by
  cases x <;> rfl

theorem neither_room :
    establishment.expected ⟨.established, .established, .established, .established,
      .established, .negated, .negated, .established, .established,
      .established, .established, .established⟩ = .negated := by decide

/-- 三件事均有记录时，使用可区分同日先后的事件序号核对登记顺序。 -/
@[legal_model] def registration : LegalModel (Nat → Nat → Nat → Bool) :=
  ⟨{ source := ⟨⟨.registered "cn_04_080", "2025-06-01", 30, "1"⟩,
        "设立幼儿园经县级人民政府教育行政部门依法审批、取得办学许可证后，依照有关法律、行政法规的规定进行相应法人登记。"⟩
     methods := [.literal]
     conclusion := "相应法人登记须在县级人民政府教育行政部门依法审批和取得办学许可证之后。"
     scopeNote := "只核登记相对两项前提的先后，不从第29条条件推断实际审批或取得许可证。"
     assumptions := ["比较已核准的事件先后，严格在后不要求相隔一天。先后不明的记录应先补证。"]
     externalFacts := ["合法审批、取得办学许可证和相应法人登记的事件序号。"] },
   fun approval licence registered => decide (max approval licence < registered)⟩

theorem registration_iff (a l r : Nat) :
    registration.expected a l r = true ↔ a < r ∧ l < r := by
  simp only [registration, decide_eq_true_eq]
  omega

theorem registration_boundary (a l : Nat) :
    registration.expected a l (max a l) = false ∧
    registration.expected a l (max a l + 1) = true := by
  simp [registration]

theorem approval_alone_insufficient (a l : Nat) (h : a < l) :
    registration.expected a l (a + 1) = false ∧
    registration.expected a l (l + 1) = true := by
  simp only [registration, decide_eq_false_iff_not, decide_eq_true_eq]
  omega

/-- 变更或终止时，对报告、公告、手续、在园儿童安置分别查证。 -/
@[legal_model] def transition :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_080", "2025-06-01", 31, "1"⟩,
        "幼儿园变更、终止的，应当按照有关规定提前向县级人民政府教育行政部门报告并向社会公告，依法办理相关手续，妥善安置在园儿童。"⟩
     methods := [.literal]
     conclusion := "变更或终止须按规定提前报告并公告，依法办手续，妥善安置在园儿童。"
     scopeNote := "仅核变更或终止的案件。提前要求按有关规定另核，不设统一天数。"
     externalFacts := ["按规定提前向县级教育行政部门报告、依法向社会公告、相关手续、所有在园儿童妥善安置。"] },
   fun report publicNotice formalities placement =>
     report.and (publicNotice.and (formalities.and placement))⟩

theorem transition_iff (r n f p : FactStatus) :
    transition.expected r n f p = .established ↔
      r = .established ∧ n = .established ∧ f = .established ∧ p = .established := by
  simp only [transition, FactStatus.and_eq_established_iff]

theorem notice_and_placement_distinct :
    transition.expected .established .negated .established .established = .negated ∧
    transition.expected .established .established .established .undetermined = .undetermined ∧
    transition.expected .established .established .established .negated = .negated := by decide

end CnLaw.Semantics.Administrative.Preschool.FacilitiesLicensing
