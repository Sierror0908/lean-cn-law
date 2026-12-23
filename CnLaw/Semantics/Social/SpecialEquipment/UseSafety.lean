import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization

/-!
# 《中华人民共和国特种设备安全法》使用管理与事故调查
2013年通过，2014-01-01施行。第33、38、40、42、47、48、72条。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_ad5e293574484b48b45047ee0ede6099.html

先核使用登记与共有管理，再查同一设备继续使用前的各项障碍，最后核调查组织。
各判断只答本条问题。日差由外部依法折算，未知事实保留未定，未触发不等于许可。
-/

namespace CnLaw.Semantics.SpecialEquipment.UseSafety
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution.LocalOrgans

/-- 登记办理相对投用的计入日差。负数在投用前，零为投用当日，正数为投用后。 -/
@[legal_model] def registration : LegalModel (Option Int → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_022", "2013-06-29", 33, "1"⟩,
        "特种设备使用单位应当在特种设备投入使用前或者投入使用后三十日内，向负责特种设备安全监督管理的部门办理使用登记，取得使用登记证书。登记标志应当置于该特种设备的显著位置。"⟩
     methods := [.literal]
     conclusion := "投用前可办，投用后三十日内包含第三十日。按日比较将投用当日计为零。"
     scopeNote := "只核使用单位办理登记的时间。未办不能视作已办，取证、标志及特定设备先行登记另核。"
     externalFacts := ["已办理的计入日差，起算与顺延另核，无可核日差给未定。"] },
   fun day => match day with
     | none => .undetermined
     | some d => .ofBool (decide (d ≤ 30))⟩

theorem registration_window (d : Int) :
    registration.expected (some d) = .established ↔ d < 0 ∨ (0 ≤ d ∧ d < 31) := by
  by_cases h : d ≤ 30 <;> simp [registration, h, FactStatus.ofBool] <;> omega

theorem registration_late (d : Option Int) :
    (registration.expected d = .negated ↔ ∃ n : Int, d = some n ∧ 31 ≤ n) ∧
    (registration.expected d = .undetermined ↔ d = none) := by
  cases d with
  | none => simp [registration]
  | some n =>
    by_cases h : n ≤ 30 <;> simp [registration, h, FactStatus.ofBool] <;> omega

example : registration.expected (some 29) = .established ∧
    registration.expected (some 30) = .established ∧
    registration.expected (some 31) = .negated ∧
    registration.expected none = .undetermined := by decide

/-- 共有设备的管理角色，按承担义务的身份区分，同一人可能兼具身份。 -/
@[legal_model, legal_non_action] inductive Manager where
  | propertyTrustee | otherTrustee | owners | actual
  deriving DecidableEq

@[legal_model] def managers : LegalModel (List Manager) :=
  ⟨{ source := ⟨⟨.registered "cn_06_022", "2013-06-29", 38, "1"⟩,
        "特种设备属于共有的，共有人可以委托物业服务单位或者其他管理人管理特种设备，受托人履行本法规定的特种设备使用单位的义务，承担相应责任。共有人未委托的，由共有人或者实际管理人履行管理义务，承担相应责任。"⟩
     methods := [.literal]
     conclusion := "分别列出可受托的两类管理人和未委托时的两类管理义务主体。"
     scopeNote := "只列明身份，不推定共同责任或内部份额。" },
   [.propertyTrustee, .otherTrustee, .owners, .actual]⟩

@[legal_model] def managerTerms : LegalModel.EnumerationMapping managers :=
  { entries := [("物业服务单位", [.propertyTrustee]), ("其他管理人", [.otherTrustee]),
                ("共有人", [.owners]), ("实际管理人", [.actual])] }

/-- 核已查明的角色是否落在该支。受托角色须确为本次受托人。
未委托仅核管理义务候选，不能据此唯一指定使用单位。 -/
@[legal_model] def responsible : LegalModel (FactStatus → FactStatus → Manager → FactStatus) :=
  ⟨{ source := managers.reading.source
     methods := [.literal]
     conclusion := "受托人履行使用单位义务并承担相应责任。未委托时共有人或实际管理人承担管理义务和相应责任。"
     scopeNote := "非共有、共有未明或否认委托却称已受托，均不能据此判责。"
     externalFacts := ["共有、委托事实及所核身份。"] },
   fun shared entrusted role =>
     if shared != .established then .undetermined else
     match role with
     | .propertyTrustee | .otherTrustee =>
       if entrusted == .established then .established else .undetermined
     | .owners | .actual => entrusted.not⟩

theorem delegation_split (r : Manager) :
    responsible.expected .established .established r = .established ↔
      r = .propertyTrustee ∨ r = .otherTrustee := by cases r <;> decide

theorem no_delegation (r : Manager) :
    responsible.expected .established .negated r =
      (if r = .owners ∨ r = .actual then .established else .undetermined) := by
  cases r <;> decide

theorem uncertain_management (s e : FactStatus) (r : Manager)
    (h : s ≠ .established ∨ e = .undetermined) :
    responsible.expected s e r = .undetermined := by
  cases s <;> cases e <;> cases r <;> simp_all [responsible, FactStatus.not]

/-- 在技术规范适用且共有、未委托已经核定时，单独确定使用单位。
实际管理人的存在未明时不给出唯一主体。 -/
@[legal_model] def unentrustedUser : LegalModel (FactStatus → FactStatus → FactStatus → Option Manager) :=
  ⟨{ source := ⟨⟨.pending "tsg-08-2026" "特种设备使用管理规则", "2026-05-01", .body, "2.1.1"⟩,
        "共有人未委托的，实际管理人是使用单位；没有实际管理人的，共有人是使用单位。"⟩
     methods := [.literal]
     supporting := [⟨managers.reading.source, .relatedProvision, "第38条未委托时的两类管理主体。"⟩]
     conclusion := "未委托时先查有无实际管理人，明确没有才确定共有人为使用单位。"
     scopeNote := "仅核本规则一般规定中的未委托路径，不裁定最终责任分担。" },
   fun shared entrusted hasActual =>
     match shared, entrusted, hasActual with
     | .established, .negated, .established => some .actual
     | .established, .negated, .negated => some .owners
     | _, _, _ => none⟩

theorem user_selection (s e a : FactStatus) :
    (unentrustedUser.expected s e a = some .actual ↔
      s = .established ∧ e = .negated ∧ a = .established) ∧
    (unentrustedUser.expected s e a = some .owners ↔
      s = .established ∧ e = .negated ∧ a = .negated) ∧
    (unentrustedUser.expected s e a = none ↔
      s ≠ .established ∨ e ≠ .negated ∨ a = .undetermined) := by
  cases s <;> cases e <;> cases a <;> decide

/-- 一个月基准日的三种比较口径。固定日只作对照，严格提前检验端点影响。 -/
@[legal_model, legal_non_action] inductive Timing where
  | deadline | exact | strictlyEarlier
  deriving DecidableEq

@[legal_model] def readings : LegalModel (List Timing) :=
  ⟨{ source := ⟨⟨.registered "cn_06_022", "2013-06-29", 40, "1"⟩,
        "特种设备使用单位应当按照安全技术规范的要求，在检验合格有效期届满前一个月向特种设备检验机构提出定期检验要求。"⟩
     methods := [.literal]
     conclusion := "同一时间短语分别测试最迟日、仅当日和必须早于该日三种解释。"
     scopeNote := "解释敏感性测试，不表示三种口径均获有权机关认可。" },
   [.deadline, .exact, .strictlyEarlier]⟩

@[legal_model] def timingTerms : LegalModel.EnumerationMapping readings :=
  { entries := [("届满前一个月", [.deadline, .exact, .strictlyEarlier])] }

/-- 对使用单位向检验机构提出的申请，以届满倒推一个日历月为零，早为负。 -/
@[legal_model] def application : LegalModel (Timing → Option Int → FactStatus) :=
  ⟨{ source := readings.reading.source
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.pending "tsg-08-2026" "特种设备使用管理规则", "2026-05-01", .body, "3.6.1"⟩,
        "使用单位应当在特种设备定期检验有效期届满的 1 个月以前，向特种设备检验机构提出定期检验申请"⟩,
        .companionNorm, "第3.6节第（1）项支持提前申请，不据此解决端点是否计入。"⟩]
     conclusion := "预留检验时间支持提前申请。分别核对早于、等于、晚于基准日的结果。"
     scopeNote := "仅比较申请时点，不从按时申请推定已检验。"
     externalFacts := ["按技术规范核定的基准日和申请日差，月末对应与期间调整另查。"] },
   fun reading offset => match offset with
     | none => .undetermined
     | some d => match reading with
       | .deadline => .ofBool (decide (d ≤ 0))
       | .exact => .ofBool (decide (d = 0))
       | .strictlyEarlier => .ofBool (decide (d < 0))⟩

theorem early_disagreement (d : Int) (h : d < 0) :
    application.expected .deadline (some d) = .established ∧
    application.expected .exact (some d) = .negated ∧
    application.expected .strictlyEarlier (some d) = .established := by
  simp [application, h, Int.le_of_lt h, Int.ne_of_lt h, FactStatus.ofBool]

theorem application_boundary (r : Timing) (d : Int) (h : 0 < d) :
    application.expected r none = .undetermined ∧
    application.expected r (some 0) = (if r = .strictlyEarlier then .negated else .established) ∧
    application.expected r (some d) = .negated := by
  cases r <;> simp [application, Int.not_le.mpr h, Int.ne_of_gt h,
    Int.not_lt.mpr (Int.le_of_lt h), FactStatus.ofBool]

/-- 同一应检周期。已检但结果未明与根本未检有别。未检却给出结果视为证据冲突。 -/
@[legal_model] def stop : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_022", "2013-06-29", 40, "3"⟩,
        "未经定期检验或者检验不合格的特种设备，不得继续使用。"⟩
     methods := [.literal]
     conclusion := "未经定期检验和检验不合格均禁止继续使用。"
     scopeNote := "首项为是否已检，次项为该次是否合格。已检事实未核时不采信孤立结果。" },
   fun inspected passed => match inspected with
     | .negated => if passed == .undetermined then .established else .undetermined
     | .established => passed.not
     | .undetermined => .undetermined⟩

theorem stop_iff (i p : FactStatus) :
    stop.expected i p = .established ↔
      (i = .negated ∧ p = .undetermined) ∨ (i = .established ∧ p = .negated) := by
  cases i <;> cases p <;> decide

theorem conflicting_result (p : FactStatus) (h : p ≠ .undetermined) :
    stop.expected .negated p = .undetermined := by
  cases p <;> simp_all [stop]

/-- 故障或异常发生后，继续使用前尚有本条障碍。检查与消除隐患均核至拟复用时。 -/
@[legal_model] def faultBarrier :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_022", "2013-06-29", 42, "1"⟩,
        "特种设备出现故障或者发生异常情况，特种设备使用单位应当对其进行全面检查，消除事故隐患，方可继续使用。"⟩
     methods := [.literal]
     conclusion := "故障或异常任一触发，全面检查和消除事故隐患须同时完成。"
     scopeNote := "限同次故障或异常，未触发不推定其他使用条件满足。" },
   fun fault abnormal checked cleared => (fault.or abnormal).and (checked.and cleared).not⟩

theorem fault_barrier_iff (f a c e : FactStatus) :
    faultBarrier.expected f a c e = .established ↔
      (f = .established ∨ a = .established) ∧ (c = .negated ∨ e = .negated) := by
  cases f <;> cases a <;> cases c <;> cases e <;> decide

theorem inspection_not_enough (a : FactStatus) :
    faultBarrier.expected .established a .established .undetermined = .undetermined ∧
    faultBarrier.expected .established a .established .negated = .established ∧
    faultBarrier.expected .established a .established .established = .negated := by
  cases a <;> decide

/-- 改造或修理引起的变更义务与继续使用前未办变更的障碍。 -/
@[legal_model] def change :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_022", "2013-06-29", 47, "1"⟩,
        "特种设备进行改造、修理，按照规定需要变更使用登记的，应当办理变更登记，方可继续使用。"⟩
     methods := [.literal]
     conclusion := "改造或修理还须按规定需要变更登记，才触发先办变更的要求。"
     scopeNote := "仅核本条先后关系，不把提交材料视为办结。"
     externalFacts := ["改造、修理、依法需要变更、拟继续使用前已办理变更。"] },
   fun modified repaired needed done =>
     let duty := (modified.or repaired).and needed
     (duty, duty.and done.not)⟩

theorem change_barrier_iff (m r n d : FactStatus) :
    (change.expected m r n d).2 = .established ↔
      (m = .established ∨ r = .established) ∧ n = .established ∧ d = .negated := by
  cases m <;> cases r <;> cases n <;> cases d <;> decide

/-- 只比较改造完成后的申请日，不由技术规范的申请窗口推导继续使用许可。 -/
@[legal_model] def modificationFiling : LegalModel (Option Int → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "tsg-08-2026" "特种设备使用管理规则", "2026-05-01", .body, "4.8.1"⟩,
        "特种设备改造完成后，使用单位应当在设备投入使用前或者投入使用后30日内向登记机关提交原使用登记证、重新填写的使用登记表（一式两份）、改造质量证明资料以及改造监督检验证书（需要监督检验的），向登记机关申请变更登记，领取新的使用登记证。"⟩
     methods := [.literal]
     conclusion := "改造变更申请的时间包括投用后三十日内，沿用相对投用日的计日比较。"
     scopeNote := "限适用本规则的改造变更申请，材料和领证另查，修理不直接套用。"
     supporting := [⟨change.reading.source, .relatedProvision, "继续使用的法定前提另核。"⟩] },
   fun offset => match offset with
     | none => .undetermined
     | some d => .ofBool (decide (d ≤ 30))⟩

theorem filing_window (d : Option Int) :
    (modificationFiling.expected d = .established ↔ ∃ n : Int, d = some n ∧ n < 31) ∧
    (modificationFiling.expected d = .undetermined ↔ d = none) := by
  cases d with
  | none => simp [modificationFiling]
  | some n =>
    by_cases h : n ≤ 30 <;> simp [modificationFiling, h, FactStatus.ofBool] <;> omega

/-- 即使投用后申请仍合时，投用前未办变更这一事实仍触发第47条障碍。 -/
theorem timely_but_blocked (d : Int) (h : 1 ≤ d ∧ d ≤ 30) (repair : FactStatus) :
    modificationFiling.expected (some d) = .established ∧
    (change.expected .established repair .established .negated).2 = .established := by
  exact ⟨(filing_window _).1.2 ⟨d, rfl, by omega⟩, by cases repair <;> rfl⟩

/-- 无改造、修理价值作为整体核定。其他报废条件包括适用技术规范的独立事由。 -/
@[legal_model] def scrap : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_022", "2013-06-29", 48, "1"⟩,
        "特种设备存在严重事故隐患，无改造、修理价值，或者达到安全技术规范规定的其他报废条件的，特种设备使用单位应当依法履行报废义务，采取必要措施消除该特种设备的使用功能，并向原登记的负责特种设备安全监督管理的部门办理使用登记证书注销手续。"⟩
     methods := [.literal, .systematic]
     conclusion := "严重隐患且无改造、修理价值为一支，其他法定技术报废条件独立成支。"
     scopeNote := "仅判断使用单位的报废义务是否触发，不据此确认消除使用功能或注销已完成。" },
   fun severe noValue other => (severe.and noValue).or other⟩

theorem scrap_iff (s v o : FactStatus) :
    scrap.expected s v o = .established ↔
      (s = .established ∧ v = .established) ∨ o = .established := by
  cases s <;> cases v <;> cases o <;> decide

/-- 已经达到设计年限、具备继续使用可能性、两种合格路径、证书变更均分别取证。 -/
@[legal_model] structure Extension where
  reached : FactStatus
  eligible : FactStatus
  inspectionPassed : FactStatus
  assessmentPassed : FactStatus
  certificateChanged : FactStatus

@[legal_model] def extension :
    LegalModel (FactStatus → FactStatus → FactStatus → Extension → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_022", "2013-06-29", 48, "2"⟩,
        "前款规定报废条件以外的特种设备，达到设计使用年限可以继续使用的，应当按照安全技术规范的要求通过检验或者安全评估，并办理使用登记证书变更，方可继续使用。允许继续使用的，应当采取加强检验、检测和维护保养等措施，确保使用安全。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨scrap.reading.source, .relatedProvision, "先排除第一款报废事由。"⟩]
     conclusion := "限报废条件以外，达到设计年限且可以继续使用，须通过检验或安全评估，并已变更使用登记证书。"
     scopeNote := "仅核本款首句要件。其他报废条件须综合适用技术规范核定，不把一项合格视为推翻报废事由。"
     externalFacts := ["同一设备在拟继续使用前的年限、可用性、检验、安全评估、证书变更。"] },
   fun s v o x => (scrap.expected s v o).not.and
     (x.reached.and (x.eligible.and ((x.inspectionPassed.or x.assessmentPassed).and x.certificateChanged)))⟩

theorem scrap_excludes_extension (s v o : FactStatus) (x : Extension)
    (h : scrap.expected s v o = .established) :
    extension.expected s v o x = .negated := by
  simp [extension, h, FactStatus.not, FactStatus.and]

theorem extension_iff (s v o : FactStatus) (x : Extension) :
    extension.expected s v o x = .established ↔
      scrap.expected s v o = .negated ∧ x.reached = .established ∧ x.eligible = .established ∧
      (x.inspectionPassed = .established ∨ x.assessmentPassed = .established) ∧
      x.certificateChanged = .established := by
  have hn (a : FactStatus) : a.not = .established ↔ a = .negated := by cases a <;> decide
  have ho (a b : FactStatus) : a.or b = .established ↔ a = .established ∨ b = .established := by
    cases a <;> cases b <;> decide
  simp [extension, FactStatus.and_eq_established_iff, hn, ho]

theorem unresolved_scrap (s v o : FactStatus) (h : scrap.expected s v o = .undetermined) :
    extension.expected s v o ⟨.established, .established, .undetermined, .established,
      .established⟩ = .undetermined := by
  simp only [extension, h]
  rfl

/-- 事故等级由外部认定。 -/
@[legal_model, legal_non_action] inductive Grade where
  | extraordinary | major | larger | general
  deriving DecidableEq

/-- 组织身份。第二项指拟受权的有关部门，授权是否成立另查。
后三项均指对应政府的特种设备安全监管部门。 -/
@[legal_model, legal_non_action] inductive Organizer where
  | council | delegate | national | provincial | districtCity
  deriving DecidableEq

@[legal_model] def extraordinaryRoute : LegalModel (List (Grade × Organizer)) :=
  ⟨{ source := ⟨⟨.registered "cn_06_022", "2013-06-29", 72, "1"⟩,
        "特种设备发生特别重大事故，由国务院或者国务院授权有关部门组织事故调查组进行调查。"⟩
     methods := [.literal]
     conclusion := "特别重大事故国务院自行组织，或由其授权有关部门组织。"
     scopeNote := "只列等级与组织身份的对应，实际权限和程序条件另核。" },
   [(.extraordinary, .council), (.extraordinary, .delegate)]⟩

@[legal_model] def extraordinaryTerms : LegalModel.EnumerationMapping extraordinaryRoute :=
  { entries := [("特别重大事故，由国务院或者国务院授权有关部门", [(.extraordinary, .council), (.extraordinary, .delegate)])] }

@[legal_model] def majorRoute : LegalModel (List (Grade × Organizer)) :=
  ⟨{ source := ⟨⟨.registered "cn_06_022", "2013-06-29", 72, "2"⟩,
        "发生重大事故，由国务院负责特种设备安全监督管理的部门会同有关部门组织事故调查组进行调查。"⟩
     methods := [.literal]
     conclusion := "重大事故由国务院负责特种设备安全监督管理的部门会同有关部门组织。"
     scopeNote := "只列等级与组织身份的对应，实际权限和程序条件另核。" },
   [(.major, .national)]⟩

@[legal_model] def majorTerms : LegalModel.EnumerationMapping majorRoute :=
  { entries := [("重大事故，由国务院负责特种设备安全监督管理的部门", [(.major, .national)])] }

@[legal_model] def largerRoute : LegalModel (List (Grade × Organizer)) :=
  ⟨{ source := ⟨⟨.registered "cn_06_022", "2013-06-29", 72, "3"⟩,
        "发生较大事故，由省、自治区、直辖市人民政府负责特种设备安全监督管理的部门会同有关部门组织事故调查组进行调查。"⟩
     methods := [.literal]
     conclusion := "较大事故由省、自治区、直辖市人民政府负责特种设备安全监督管理的部门会同有关部门组织。"
     scopeNote := "只列等级与组织身份的对应，实际权限和程序条件另核。" },
   [(.larger, .provincial)]⟩

@[legal_model] def largerTerms : LegalModel.EnumerationMapping largerRoute :=
  { entries := [("较大事故，由省、自治区、直辖市人民政府负责特种设备安全监督管理的部门", [(.larger, .provincial)])] }

@[legal_model] def generalRoute : LegalModel (List (Grade × Organizer)) :=
  ⟨{ source := ⟨⟨.registered "cn_06_022", "2013-06-29", 72, "4"⟩,
        "发生一般事故，由设区的市级人民政府负责特种设备安全监督管理的部门会同有关部门组织事故调查组进行调查。"⟩
     methods := [.literal]
     conclusion := "一般事故由设区的市级人民政府负责特种设备安全监督管理的部门会同有关部门组织。"
     scopeNote := "只列等级与组织身份的对应，实际权限和程序条件另核。" },
   [(.general, .districtCity)]⟩

@[legal_model] def generalTerms : LegalModel.EnumerationMapping generalRoute :=
  { entries := [("一般事故，由设区的市级人民政府负责特种设备安全监督管理的部门", [(.general, .districtCity)])] }

/-- 对应政府的身份或类别。受权部门一支指授权来源，监管部门一支指所属政府，
不能把监管部门自身等同于政府。 -/
@[legal_model, legal_organization_use] def extraordinaryRefs :
    OrganizationReferences extraordinaryTerms := ⟨fun _ => some (.organization stateCouncilOrgId)⟩
@[legal_model, legal_organization_use] def majorRefs :
    OrganizationReferences majorTerms := ⟨fun _ => some (.organization stateCouncilOrgId)⟩
@[legal_model, legal_organization_use] def largerRefs :
    OrganizationReferences largerTerms := ⟨fun _ => some (.organizationType localGovernmentType)⟩
@[legal_model, legal_organization_use] def generalRefs :
    OrganizationReferences generalTerms := ⟨fun _ => some (.organizationType localGovernmentType)⟩

example : extraordinaryRefs.referent (.extraordinary, .delegate) = some (.organization stateCouncilOrgId) ∧
    majorRefs.referent (.major, .national) = some (.organization stateCouncilOrgId) ∧
    largerRefs.referent (.larger, .provincial) = some (.organizationType localGovernmentType) ∧
    generalRefs.referent (.general, .districtCity) = some (.organizationType localGovernmentType) := by decide

/-- 核拟议组织方案是否符合本条。等级或身份不明、组合不在本条时不推定其他权限。
授权限第一款的有关部门，会同限第二至四款。 -/
@[legal_model] def investigation :
    LegalModel (Option Grade → Option Organizer → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := extraordinaryRoute.reading.source
     methods := [.literal, .systematic]
     supporting := [
       ⟨majorRoute.reading.source, .relatedProvision, "重大事故的组织和会同。"⟩,
       ⟨largerRoute.reading.source, .relatedProvision, "较大事故的组织和会同。"⟩,
       ⟨generalRoute.reading.source, .relatedProvision, "一般事故的组织和会同。"⟩]
     conclusion := "国务院自行组织无须另证授权，受权路径须查国务院授权，另三档均须会同有关部门。"
     scopeNote := "仅核法定组织方式，域外身份未定，不处理备案、罚款和个案提级调查。"
     externalFacts := ["事故等级、拟议身份及属地、国务院具体授权、会同有关部门事实。"] },
   fun grade actor authorized joint =>
     match grade, actor with
     | some g, some a =>
       if (g, a) ∈ extraordinaryRoute.expected then
         if a == .council then .established else authorized
       else if (g, a) ∈ majorRoute.expected ++ largerRoute.expected ++ generalRoute.expected then joint
       else .undetermined
     | _, _ => .undetermined⟩

theorem investigation_iff (g : Option Grade) (a : Option Organizer) (u j : FactStatus) :
    investigation.expected g a u j = .established ↔
      (g = some .extraordinary ∧ (a = some .council ∨ (a = some .delegate ∧ u = .established))) ∨
      (j = .established ∧ ((g = some .major ∧ a = some .national) ∨
        (g = some .larger ∧ a = some .provincial) ∨ (g = some .general ∧ a = some .districtCity))) := by
  cases g with
  | none => simp [investigation]
  | some g =>
    cases a with
    | none => simp [investigation]
    | some a => cases g <;> cases a <;>
        simp [investigation, extraordinaryRoute, majorRoute, largerRoute, generalRoute, and_comm]

theorem unknown_organizer (g : Option Grade) (a : Option Organizer) (u j : FactStatus) :
    investigation.expected g none u j = .undetermined ∧
    investigation.expected none a u j = .undetermined := by cases g <;> exact ⟨rfl, rfl⟩

example : investigation.expected (some .major) (some .national) .established .negated = .negated ∧
    investigation.expected (some .extraordinary) (some .delegate) .undetermined .established =
      .undetermined := by decide

-- 逐款固定定位，避免相邻条号误写而计算结果不变。
example :
    [registration.reading.source, managers.reading.source, readings.reading.source,
     stop.reading.source, faultBarrier.reading.source, change.reading.source,
     scrap.reading.source, extension.reading.source, extraordinaryRoute.reading.source,
     majorRoute.reading.source, largerRoute.reading.source, generalRoute.reading.source].map
        (fun s => (s.provision.article, s.provision.paragraph)) =
    [(33, "1"), (38, "1"), (40, "1"), (40, "3"), (42, "1"), (47, "1"),
     (48, "1"), (48, "2"), (72, "1"), (72, "2"), (72, "3"), (72, "4")] := by decide

/-! ## 逐条原文—规则机器核验投影（第 33、38、40、42、47、48、72 条） -/

/-- 第 33、38、40、42、47、48、72 条各规范分句。 -/
@[legal_model, legal_non_action] inductive UseSafetyClause where
  | art33RegistrationAndSign
  | art38DelegatePermission
  | art38TrusteeDuty
  | art38UndelegatedDuty
  | art40Para1ApplyInspection
  | art40Para2AgencyInspect
  | art40Para2PlaceSign
  | art40Para3ProhibitUse
  | art42FaultCheckAndClear
  | art47ChangeRegistration
  | art48Para1ScrapDuty
  | art48Para2ContinueUseCheck
  | art48Para2StrengthenMeasures
  | art72Para1ExtraordinaryInvestigation
  | art72Para2MajorInvestigation
  | art72Para3LargerInvestigation
  | art72Para4GeneralInvestigation
  | art72Para5InvestigationReport
  deriving DecidableEq, Repr

@[legal_model] def art33ClauseModel : LegalModel (List UseSafetyClause) :=
  registration.reading.source.literalModel
    "使用单位须在投入使用前或后三十日内办理使用登记、取得证书并置放登记标志。"
    "仅核对第 33 条全文。"
    [.art33RegistrationAndSign]
@[legal_model] def art33ClauseMap : LegalModel.EnumerationMapping art33ClauseModel :=
  art33ClauseModel.mapSingleExplicit
    "特种设备使用单位应当在特种设备投入使用前或者投入使用后三十日内，向负责特种设备安全监督管理的部门办理使用登记，取得使用登记证书。登记标志应当置于该特种设备的显著位置"
    [.art33RegistrationAndSign]
@[norm_projection] def art33ClauseProjection : LegalModel.EnumerationProjection art33ClauseModel :=
  art33ClauseMap.statement .duty "特种设备使用单位"
    (decode := art33ClauseMap.decodeExact
      "向负责特种设备安全监督管理的部门办理使用登记，取得使用登记证书，并将登记标志置于该特种设备的显著位置"
      "特种设备使用单位应当在特种设备投入使用前或者投入使用后三十日内，向负责特种设备安全监督管理的部门办理使用登记，取得使用登记证书。登记标志应当置于该特种设备的显著位置")
    (proceduralTiming := some "在特种设备投入使用前或者投入使用后三十日内")
    (quantityConstraint := some "三十日")

@[legal_model] def art38DelegateModel : LegalModel (List UseSafetyClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_022", "2013-06-29"⟩ 38 "1"
    "特种设备属于共有的，共有人可以委托物业服务单位或者其他管理人管理特种设备").literalModel
    "共有人可以委托物业服务单位或者其他管理人管理共有特种设备。"
    "仅核对第 38 条委托许可分句。"
    [.art38DelegatePermission]
@[legal_model] def art38DelegateMap : LegalModel.EnumerationMapping art38DelegateModel :=
  art38DelegateModel.mapSingleExplicit
    "特种设备属于共有的，共有人可以委托物业服务单位或者其他管理人管理特种设备"
    [.art38DelegatePermission]
@[norm_projection] def art38DelegateProjection : LegalModel.EnumerationProjection art38DelegateModel :=
  art38DelegateMap.statement .permission "共有人"
    (decode := art38DelegateMap.decodeExact
      "委托物业服务单位或者其他管理人管理特种设备"
      "特种设备属于共有的，共有人可以委托物业服务单位或者其他管理人管理特种设备")
    (prerequisites := ["特种设备属于共有"])

@[legal_model] def art38TrusteeModel : LegalModel (List UseSafetyClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_022", "2013-06-29"⟩ 38 "1"
    "受托人履行本法规定的特种设备使用单位的义务，承担相应责任。").literalModel
    "受托人履行使用单位义务并承担相应责任。"
    "仅核对第 38 条受托人义务分句。"
    [.art38TrusteeDuty]
@[legal_model] def art38TrusteeMap : LegalModel.EnumerationMapping art38TrusteeModel :=
  art38TrusteeModel.mapSingleExplicit "受托人履行本法规定的特种设备使用单位的义务，承担相应责任" [.art38TrusteeDuty]
@[norm_projection] def art38TrusteeProjection : LegalModel.EnumerationProjection art38TrusteeModel :=
  art38TrusteeMap.statement .duty "受托人"
    (decode := art38TrusteeMap.decodeExact
      "履行本法规定的特种设备使用单位的义务，承担相应责任"
      "受托人履行本法规定的特种设备使用单位的义务，承担相应责任")
    (prerequisites := ["接受共有人委托管理特种设备"])

@[legal_model] def art38UndelegatedModel : LegalModel (List UseSafetyClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_022", "2013-06-29"⟩ 38 "1"
    "共有人未委托的，由共有人或者实际管理人履行管理义务，承担相应责任。").literalModel
    "未委托时由共有人或者实际管理人履行管理义务并承担相应责任。"
    "仅核对第 38 条未委托义务分句。"
    [.art38UndelegatedDuty]
@[legal_model] def art38UndelegatedMap : LegalModel.EnumerationMapping art38UndelegatedModel :=
  art38UndelegatedModel.mapSingleExplicit "共有人未委托的，由共有人或者实际管理人履行管理义务，承担相应责任" [.art38UndelegatedDuty]
@[norm_projection] def art38UndelegatedProjection : LegalModel.EnumerationProjection art38UndelegatedModel :=
  art38UndelegatedMap.statement .duty "共有人或实际管理人"
    (decode := art38UndelegatedMap.decodeExact
      "履行管理义务，承担相应责任"
      "共有人未委托的，由共有人或者实际管理人履行管理义务，承担相应责任")
    (prerequisites := ["共有人未委托管理人"])

@[legal_model] def art40Para1Model : LegalModel (List UseSafetyClause) :=
  readings.reading.source.literalModel
    "使用单位须在检验合格有效期届满前一个月提出定期检验要求。"
    "仅核对第 40 条第 1 款。"
    [.art40Para1ApplyInspection]
@[legal_model] def art40Para1Map : LegalModel.EnumerationMapping art40Para1Model :=
  art40Para1Model.mapSingleExplicit
    "特种设备使用单位应当按照安全技术规范的要求，在检验合格有效期届满前一个月向特种设备检验机构提出定期检验要求"
    [.art40Para1ApplyInspection]
@[norm_projection] def art40Para1Projection : LegalModel.EnumerationProjection art40Para1Model :=
  art40Para1Map.statement .duty "特种设备使用单位"
    (decode := art40Para1Map.decodeExact
      "向特种设备检验机构提出定期检验要求"
      "特种设备使用单位应当按照安全技术规范的要求，在检验合格有效期届满前一个月向特种设备检验机构提出定期检验要求")
    (prerequisites := ["按照安全技术规范的要求"])
    (proceduralTiming := some "在检验合格有效期届满前一个月")
    (quantityConstraint := some "一个月")

@[legal_model] def art40Para2AgencyModel : LegalModel (List UseSafetyClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_022", "2013-06-29"⟩ 40 "2"
    "特种设备检验机构接到定期检验要求后，应当按照安全技术规范的要求及时进行安全性能检验。").literalModel
    "检验机构接到定期检验要求后须及时进行安全性能检验。"
    "仅核对第 40 条第 2 款前句。"
    [.art40Para2AgencyInspect]
@[legal_model] def art40Para2AgencyMap : LegalModel.EnumerationMapping art40Para2AgencyModel :=
  art40Para2AgencyModel.mapSingleExplicit
    "特种设备检验机构接到定期检验要求后，应当按照安全技术规范的要求及时进行安全性能检验"
    [.art40Para2AgencyInspect]
@[norm_projection] def art40Para2AgencyProjection : LegalModel.EnumerationProjection art40Para2AgencyModel :=
  art40Para2AgencyMap.statement .duty "特种设备检验机构"
    (decode := art40Para2AgencyMap.decodeExact
      "及时进行安全性能检验"
      "特种设备检验机构接到定期检验要求后，应当按照安全技术规范的要求及时进行安全性能检验")
    (prerequisites := ["接到定期检验要求后", "按照安全技术规范的要求"])
    (proceduralTiming := some "及时")

@[legal_model] def art40Para2SignModel : LegalModel (List UseSafetyClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_022", "2013-06-29"⟩ 40 "2"
    "特种设备使用单位应当将定期检验标志置于该特种设备的显著位置。").literalModel
    "使用单位须将定期检验标志置于特种设备显著位置。"
    "仅核对第 40 条第 2 款后句。"
    [.art40Para2PlaceSign]
@[legal_model] def art40Para2SignMap : LegalModel.EnumerationMapping art40Para2SignModel :=
  art40Para2SignModel.mapSingleExplicit "特种设备使用单位应当将定期检验标志置于该特种设备的显著位置" [.art40Para2PlaceSign]
@[norm_projection] def art40Para2SignProjection : LegalModel.EnumerationProjection art40Para2SignModel :=
  art40Para2SignMap.statement .duty "特种设备使用单位"
    (decode := art40Para2SignMap.decodeExact
      "将定期检验标志置于该特种设备的显著位置"
      "特种设备使用单位应当将定期检验标志置于该特种设备的显著位置")

@[legal_model] def art40Para3Model : LegalModel (List UseSafetyClause) :=
  stop.reading.source.literalModel
    "未经定期检验或者检验不合格的特种设备不得继续使用。"
    "仅核对第 40 条第 3 款。"
    [.art40Para3ProhibitUse]
@[legal_model] def art40Para3Map : LegalModel.EnumerationMapping art40Para3Model :=
  art40Para3Model.mapSingleExplicit "未经定期检验或者检验不合格的特种设备，不得继续使用" [.art40Para3ProhibitUse]
@[norm_projection] def art40Para3Projection : LegalModel.EnumerationProjection art40Para3Model :=
  art40Para3Map.statement .prohibition "特种设备使用单位"
    (decode := art40Para3Map.decodeExact
      "不得继续使用未经定期检验或者检验不合格的特种设备"
      "未经定期检验或者检验不合格的特种设备，不得继续使用")
    (prerequisites := ["未经定期检验或者检验不合格"])

@[legal_model] def art42ClauseModel : LegalModel (List UseSafetyClause) :=
  faultBarrier.reading.source.literalModel
    "出现故障或异常情况时须全面检查并消除事故隐患方可继续使用。"
    "仅核对第 42 条全文。"
    [.art42FaultCheckAndClear]
@[legal_model] def art42ClauseMap : LegalModel.EnumerationMapping art42ClauseModel :=
  art42ClauseModel.mapSingleExplicit
    "特种设备出现故障或者发生异常情况，特种设备使用单位应当对其进行全面检查，消除事故隐患，方可继续使用"
    [.art42FaultCheckAndClear]
@[norm_projection] def art42ClauseProjection : LegalModel.EnumerationProjection art42ClauseModel :=
  art42ClauseMap.statement .duty "特种设备使用单位"
    (decode := art42ClauseMap.decodeExact
      "对特种设备进行全面检查，消除事故隐患，方可继续使用"
      "特种设备出现故障或者发生异常情况，特种设备使用单位应当对其进行全面检查，消除事故隐患，方可继续使用")
    (prerequisites := ["特种设备出现故障或者发生异常情况"])

@[legal_model] def art47ClauseModel : LegalModel (List UseSafetyClause) :=
  change.reading.source.literalModel
    "改造、修理按规定需要变更使用登记的，须办理变更登记方可继续使用。"
    "仅核对第 47 条全文。"
    [.art47ChangeRegistration]
@[legal_model] def art47ClauseMap : LegalModel.EnumerationMapping art47ClauseModel :=
  art47ClauseModel.mapSingleExplicit
    "特种设备进行改造、修理，按照规定需要变更使用登记的，应当办理变更登记，方可继续使用"
    [.art47ChangeRegistration]
@[norm_projection] def art47ClauseProjection : LegalModel.EnumerationProjection art47ClauseModel :=
  art47ClauseMap.statement .duty "特种设备使用单位"
    (decode := art47ClauseMap.decodeExact
      "办理变更登记，方可继续使用"
      "特种设备进行改造、修理，按照规定需要变更使用登记的，应当办理变更登记，方可继续使用")
    (prerequisites := ["特种设备进行改造、修理，按照规定需要变更使用登记的"])

@[legal_model] def art48Para1Model : LegalModel (List UseSafetyClause) :=
  scrap.reading.source.literalModel
    "符合报废条件时使用单位须履行报废义务、消除使用功能并办理证书注销手续。"
    "仅核对第 48 条第 1 款。"
    [.art48Para1ScrapDuty]
@[legal_model] def art48Para1Map : LegalModel.EnumerationMapping art48Para1Model :=
  art48Para1Model.mapSingleExplicit
    "特种设备存在严重事故隐患，无改造、修理价值，或者达到安全技术规范规定的其他报废条件的，特种设备使用单位应当依法履行报废义务，采取必要措施消除该特种设备的使用功能，并向原登记的负责特种设备安全监督管理的部门办理使用登记证书注销手续"
    [.art48Para1ScrapDuty]
@[norm_projection] def art48Para1Projection : LegalModel.EnumerationProjection art48Para1Model :=
  art48Para1Map.statement .duty "特种设备使用单位"
    (decode := art48Para1Map.decodeExact
      "依法履行报废义务，采取必要措施消除该特种设备的使用功能，并向原登记的负责特种设备安全监督管理的部门办理使用登记证书注销手续"
      "特种设备存在严重事故隐患，无改造、修理价值，或者达到安全技术规范规定的其他报废条件的，特种设备使用单位应当依法履行报废义务，采取必要措施消除该特种设备的使用功能，并向原登记的负责特种设备安全监督管理的部门办理使用登记证书注销手续")
    (prerequisites := ["特种设备存在严重事故隐患，无改造、修理价值，或者达到安全技术规范规定的其他报废条件"])

@[legal_model] def art48Para2ContinueModel : LegalModel (List UseSafetyClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_022", "2013-06-29"⟩ 48 "2"
    "前款规定报废条件以外的特种设备，达到设计使用年限可以继续使用的，应当按照安全技术规范的要求通过检验或者安全评估，并办理使用登记证书变更，方可继续使用。").literalModel
    "报废条件以外达设计使用年限可继续使用的须检验或安全评估并办理证书变更。"
    "仅核对第 48 条第 2 款前句。"
    [.art48Para2ContinueUseCheck]
@[legal_model] def art48Para2ContinueMap : LegalModel.EnumerationMapping art48Para2ContinueModel :=
  art48Para2ContinueModel.mapSingleExplicit
    "前款规定报废条件以外的特种设备，达到设计使用年限可以继续使用的，应当按照安全技术规范的要求通过检验或者安全评估，并办理使用登记证书变更，方可继续使用"
    [.art48Para2ContinueUseCheck]
@[norm_projection] def art48Para2ContinueProjection : LegalModel.EnumerationProjection art48Para2ContinueModel :=
  art48Para2ContinueMap.statement .duty "特种设备使用单位"
    (decode := art48Para2ContinueMap.decodeExact
      "按照安全技术规范的要求通过检验或者安全评估，并办理使用登记证书变更，方可继续使用"
      "前款规定报废条件以外的特种设备，达到设计使用年限可以继续使用的，应当按照安全技术规范的要求通过检验或者安全评估，并办理使用登记证书变更，方可继续使用")
    (prerequisites := ["前款规定报废条件以外的特种设备，达到设计使用年限可以继续使用的"])

@[legal_model] def art48Para2MeasuresModel : LegalModel (List UseSafetyClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_022", "2013-06-29"⟩ 48 "2"
    "允许继续使用的，应当采取加强检验、检测和维护保养等措施，确保使用安全。").literalModel
    "允许继续使用的须采取加强检验、检测和维护保养等措施确保安全。"
    "仅核对第 48 条第 2 款后句。"
    [.art48Para2StrengthenMeasures]
@[legal_model] def art48Para2MeasuresMap : LegalModel.EnumerationMapping art48Para2MeasuresModel :=
  art48Para2MeasuresModel.mapSingleExplicit
    "允许继续使用的，应当采取加强检验、检测和维护保养等措施，确保使用安全"
    [.art48Para2StrengthenMeasures]
@[norm_projection] def art48Para2MeasuresProjection : LegalModel.EnumerationProjection art48Para2MeasuresModel :=
  art48Para2MeasuresMap.statement .duty "特种设备使用单位"
    (decode := art48Para2MeasuresMap.decodeExact
      "采取加强检验、检测和维护保养等措施，确保使用安全"
      "允许继续使用的，应当采取加强检验、检测和维护保养等措施，确保使用安全")
    (prerequisites := ["允许继续使用的"])

@[legal_model] def art72Para1ClauseModel : LegalModel (List UseSafetyClause) :=
  extraordinaryRoute.reading.source.literalModel
    "特种设备发生特别重大事故，由国务院或者国务院授权有关部门组织事故调查组进行调查。"
    "仅核对第 72 条第 1 款全文。"
    [.art72Para1ExtraordinaryInvestigation]
@[legal_model] def art72Para1ClauseMap : LegalModel.EnumerationMapping art72Para1ClauseModel :=
  art72Para1ClauseModel.mapSingleExplicit
    "特种设备发生特别重大事故，由国务院或者国务院授权有关部门组织事故调查组进行调查"
    [.art72Para1ExtraordinaryInvestigation]
@[legal_model, legal_organization_use] def art72Para1ClauseRefs :
    OrganizationReferences art72Para1ClauseMap :=
  ⟨fun _ => some (.organization stateCouncilOrgId)⟩
@[norm_projection] def art72Para1Projection : LegalModel.EnumerationProjection art72Para1ClauseModel :=
  art72Para1ClauseMap.statement .procedure "国务院或者国务院授权有关部门"
    (decode := art72Para1ClauseMap.decodeExact
      "组织事故调查组进行调查"
      "特种设备发生特别重大事故，由国务院或者国务院授权有关部门组织事故调查组进行调查")
    (prerequisites := ["特种设备发生特别重大事故"])

@[legal_model] def art72Para2ClauseModel : LegalModel (List UseSafetyClause) :=
  majorRoute.reading.source.literalModel
    "发生重大事故，由国务院负责特种设备安全监督管理的部门会同有关部门组织事故调查组进行调查。"
    "仅核对第 72 条第 2 款全文。"
    [.art72Para2MajorInvestigation]
@[legal_model] def art72Para2ClauseMap : LegalModel.EnumerationMapping art72Para2ClauseModel :=
  art72Para2ClauseModel.mapSingleExplicit
    "发生重大事故，由国务院负责特种设备安全监督管理的部门会同有关部门组织事故调查组进行调查"
    [.art72Para2MajorInvestigation]
@[legal_model, legal_organization_use] def art72Para2ClauseRefs :
    OrganizationReferences art72Para2ClauseMap :=
  ⟨fun _ => some (.organization stateCouncilOrgId)⟩
@[norm_projection] def art72Para2Projection : LegalModel.EnumerationProjection art72Para2ClauseModel :=
  art72Para2ClauseMap.statement .procedure "国务院负责特种设备安全监督管理的部门会同有关部门"
    (decode := art72Para2ClauseMap.decodeExact
      "组织事故调查组进行调查"
      "发生重大事故，由国务院负责特种设备安全监督管理的部门会同有关部门组织事故调查组进行调查")
    (prerequisites := ["发生重大事故"])

@[legal_model] def art72Para3ClauseModel : LegalModel (List UseSafetyClause) :=
  largerRoute.reading.source.literalModel
    "发生较大事故，由省、自治区、直辖市人民政府负责特种设备安全监督管理的部门会同有关部门组织事故调查组进行调查。"
    "仅核对第 72 条第 3 款全文。"
    [.art72Para3LargerInvestigation]
@[legal_model] def art72Para3ClauseMap : LegalModel.EnumerationMapping art72Para3ClauseModel :=
  art72Para3ClauseModel.mapSingleExplicit
    "发生较大事故，由省、自治区、直辖市人民政府负责特种设备安全监督管理的部门会同有关部门组织事故调查组进行调查"
    [.art72Para3LargerInvestigation]
@[legal_model, legal_organization_use] def art72Para3ClauseRefs :
    OrganizationReferences art72Para3ClauseMap :=
  ⟨fun _ => some (.organizationType localGovernmentType)⟩
@[norm_projection] def art72Para3Projection : LegalModel.EnumerationProjection art72Para3ClauseModel :=
  art72Para3ClauseMap.statement .procedure "省、自治区、直辖市人民政府负责特种设备安全监督管理的部门会同有关部门"
    (decode := art72Para3ClauseMap.decodeExact
      "组织事故调查组进行调查"
      "发生较大事故，由省、自治区、直辖市人民政府负责特种设备安全监督管理的部门会同有关部门组织事故调查组进行调查")
    (prerequisites := ["发生较大事故"])

@[legal_model] def art72Para4ClauseModel : LegalModel (List UseSafetyClause) :=
  generalRoute.reading.source.literalModel
    "发生一般事故，由设区的市级人民政府负责特种设备安全监督管理的部门会同有关部门组织事故调查组进行调查。"
    "仅核对第 72 条第 4 款全文。"
    [.art72Para4GeneralInvestigation]
@[legal_model] def art72Para4ClauseMap : LegalModel.EnumerationMapping art72Para4ClauseModel :=
  art72Para4ClauseModel.mapSingleExplicit
    "发生一般事故，由设区的市级人民政府负责特种设备安全监督管理的部门会同有关部门组织事故调查组进行调查"
    [.art72Para4GeneralInvestigation]
@[legal_model, legal_organization_use] def art72Para4ClauseRefs :
    OrganizationReferences art72Para4ClauseMap :=
  ⟨fun _ => some (.organizationType localGovernmentType)⟩
@[norm_projection] def art72Para4Projection : LegalModel.EnumerationProjection art72Para4ClauseModel :=
  art72Para4ClauseMap.statement .procedure "设区的市级人民政府负责特种设备安全监督管理的部门会同有关部门"
    (decode := art72Para4ClauseMap.decodeExact
      "组织事故调查组进行调查"
      "发生一般事故，由设区的市级人民政府负责特种设备安全监督管理的部门会同有关部门组织事故调查组进行调查")
    (prerequisites := ["发生一般事故"])

@[legal_model] def art72Para5Model : LegalModel (List UseSafetyClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_022", "2013-06-29"⟩ 72 "5" "事故调查组应当依法、独立、公正开展调查，提出事故调查报告。").literalModel
    "事故调查组须依法、独立、公正开展调查并提出事故调查报告。"
    "仅核对第 72 条第 5 款。"
    [.art72Para5InvestigationReport]
@[legal_model] def art72Para5Map : LegalModel.EnumerationMapping art72Para5Model :=
  art72Para5Model.mapSingleExplicit "事故调查组应当依法、独立、公正开展调查，提出事故调查报告" [.art72Para5InvestigationReport]
@[norm_projection] def art72Para5Projection : LegalModel.EnumerationProjection art72Para5Model :=
  art72Para5Map.statement .duty "事故调查组"
    (decode := art72Para5Map.decodeExact
      "依法、独立、公正开展调查，提出事故调查报告"
      "事故调查组应当依法、独立、公正开展调查，提出事故调查报告")

end CnLaw.Semantics.SpecialEquipment.UseSafety
