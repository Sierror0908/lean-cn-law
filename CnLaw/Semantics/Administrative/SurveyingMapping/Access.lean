import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.Constitution.GeneralPrinciples.AdministrativeDivisions
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization

/-!
# 《中华人民共和国测绘法》测绘准入、成果使用与批准手续
2017年修订，2017-07-01施行。第8、27、29、34、36、37、43条。
先查活动主体与资格，再查同一成果的使用、公布，最后对照标志迁建审批。
每次核对同一主体、对象与事件。未知或证据冲突的单项记未定。
各判断只回答所列要件，不推导整体许可、免责或处罚。
-/
namespace CnLaw.Semantics.SurveyingMapping.Access
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

@[legal_auxiliary "三值析取确证的等价展开"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-- 主体或场景未经确认时不对其作出本条评价。 -/
@[legal_model] def withinScope (scope result : FactStatus) : FactStatus :=
  if scope = .established then result else .undetermined

/-- 第8条第1款。区域按单一作业地点核实，其他管辖海域不含领域。
批准与会同须指同一决定。 -/
@[legal_model] structure ForeignWork where
  foreignActor : FactStatus
  territory : FactStatus
  otherWaters : FactStatus
  centralApproval : FactStatus
  militaryParticipation : FactStatus

@[legal_model] def approval : LegalModel (ForeignWork → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_018", "2017-04-27"⟩ 8 "1"
       "外国的组织或者个人在中华人民共和国领域和中华人民共和国管辖的其他海域从事测绘活动，应当经国务院测绘地理信息主管部门会同军队测绘部门批准，并遵守中华人民共和国有关法律、行政法规的规定。"
     methods := [.literal]
     conclusion := "两类地域都须由国务院测绘地理信息主管部门会同军队测绘部门批准。"
     scopeNote := "只判断批准手续，单点地域记录互斥而同时肯定时退回核实。"
     externalFacts := ["外国组织或个人身份、地点及同一审批中的两部门行为。"] },
   fun w => withinScope (w.foreignActor.and (w.territory.or w.otherWaters))
     (if w.territory.and w.otherWaters = .established then .undetermined
      else w.centralApproval.and w.militaryParticipation)⟩

/-- 第2款单独评价境内合作及两项禁令。 -/
@[legal_model] def cooperation :
    LegalModel (ForeignWork → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_018", "2017-04-27"⟩ 8 "2"
       "外国的组织或者个人在中华人民共和国领域从事测绘活动，应当与中华人民共和国有关部门或者单位合作进行，并不得涉及国家秘密和危害国家安全。"
     methods := [.literal]
     conclusion := "领域内须与中方有关部门或单位合作，不得涉密，也不得危害国家安全。"
     scopeNote := "不把领域外其他管辖海域纳入本款，不推定域外许可。合作形式另核。"
     externalFacts := ["合作对象与事实、是否涉及国家秘密、是否危害国家安全。"] },
   fun w partner secret harm =>
     withinScope (w.foreignActor.and w.territory)
       (if w.otherWaters = .established then .undetermined
        else partner.and (secret.or harm).not)⟩

theorem maritime_limits (a m p s h : FactStatus) :
    let w : ForeignWork := ⟨.established, .negated, .established, a, m⟩
    (approval.expected w = .established ↔ a = .established ∧ m = .established) ∧
    cooperation.expected w p s h = .undetermined := by
  exact ⟨FactStatus.and_eq_established_iff a m, rfl⟩

theorem domestic_requirements (a m p s h : FactStatus) :
    let w : ForeignWork := ⟨.established, .established, .negated, a, m⟩
    (approval.expected w).and (cooperation.expected w p s h) = .established ↔
      (a = .established ∧ m = .established) ∧
      p = .established ∧ s = .negated ∧ h = .negated := by
  change (a.and m).and (p.and (s.or h).not) = _ ↔ _
  simp only [FactStatus.and_eq_established_iff]
  cases s <;> cases h <;> simp [FactStatus.or, FactStatus.not]

theorem inconsistent_location (a m p s h : FactStatus) :
    let w : ForeignWork := ⟨.established, .established, .established, a, m⟩
    approval.expected w = .undetermined ∧ cooperation.expected w p s h = .undetermined :=
  ⟨rfl, rfl⟩

/-- 第27条第2款各项分别取证。第3、4项内部也须全部满足。 -/
@[legal_model, legal_non_action] inductive Requirement where
  | personality | staff | equipment | facilities | quality | safety | security | archives
  deriving DecidableEq

@[legal_model] def requirements : LegalModel (List Requirement) :=
  ⟨{ source := .inEdition ⟨"cn_04_018", "2017-04-27"⟩ 27 "2"
       "从事测绘活动的单位应当具备下列条件，并依法取得相应等级的测绘资质证书，方可从事测绘活动："
     supporting := [
       ⟨.inEdition ⟨"cn_04_018", "2017-04-27"⟩ 27 "2.1"
       "（一）有法人资格；", .relatedProvision, "法人资格。"⟩,
       ⟨.inEdition ⟨"cn_04_018", "2017-04-27"⟩ 27 "2.2"
       "（二）有与从事的测绘活动相适应的专业技术人员；", .relatedProvision, "人员须与活动相适应。"⟩,
       ⟨.inEdition ⟨"cn_04_018", "2017-04-27"⟩ 27 "2.3"
       "（三）有与从事的测绘活动相适应的技术装备和设施；", .relatedProvision, "装备与设施均须适应。"⟩,
       ⟨.inEdition ⟨"cn_04_018", "2017-04-27"⟩ 27 "2.4"
       "（四）有健全的技术和质量保证体系、安全保障措施、信息安全保密管理制度以及测绘成果和资料档案管理制度。", .relatedProvision, "体系、措施及两项制度均须健全。"⟩]
     methods := [.literal]
     conclusion := "四项累积，另需依法取得相应等级资质证书。"
     scopeNote := "只核从事测绘活动的单位的准入条件，不判断发证机关。"
     externalFacts := ["各项适配性、健全性、单位身份及依法取得相应等级证书的事实。"] },
   [.personality, .staff, .equipment, .facilities, .quality, .safety, .security, .archives]⟩

@[legal_model] def requirementTerms : LegalModel.EnumerationMapping requirements where
  entries := [("法人资格", [.personality]), ("专业技术人员", [.staff]),
    ("技术装备", [.equipment]), ("设施", [.facilities]), ("技术和质量保证体系", [.quality]),
    ("安全保障措施", [.safety]), ("信息安全保密管理制度", [.security]),
    ("测绘成果和资料档案管理制度", [.archives])]

@[legal_model] def qualified :
    LegalModel (FactStatus → FactStatus → (Requirement → FactStatus) → FactStatus) :=
  ⟨requirements.reading, fun unit cert evidence =>
    withinScope unit (cert.and (FactStatus.all (requirements.expected.map evidence)))⟩

theorem qualification_iff (cert : FactStatus) (f : Requirement → FactStatus) :
    qualified.expected .established cert f = .established ↔
      cert = .established ∧ ∀ r, f r = .established := by
  change cert.and (FactStatus.all (requirements.expected.map f)) = _ ↔ _
  simp only [requirements, List.map, FactStatus.all, FactStatus.and_eq_established_iff,
    and_true]
  constructor
  · rintro ⟨c, a, b, d, e, g, h, i, j⟩
    exact ⟨c, fun r => by cases r <;> assumption⟩
  · exact fun ⟨c, h⟩ => ⟨c, h _, h _, h _, h _, h _, h _, h _, h _⟩

/-- 第29条第1款。后两项分别是借用其他测绘单位名义和允许其他单位使用本单位名义。 -/
@[legal_model] def prohibited :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_018", "2017-04-27"⟩ 29 "1"
       "测绘单位不得超越资质等级许可的范围从事测绘活动，不得以其他测绘单位的名义从事测绘活动，不得允许其他单位以本单位的名义从事测绘活动。"
     methods := [.literal]
     conclusion := "超范围、借名、出借名义各自足以触及禁令，可同时成立。"
     scopeNote := "只检查测绘单位，不从持证推断履行本款。"
     externalFacts := ["单位身份、实际作业是否越级越范围、以谁的名义作业和许可事实。"] },
   fun unit excess borrow lend => withinScope unit (excess.or (borrow.or lend))⟩

theorem prohibition_iff (u x b l : FactStatus) :
    prohibited.expected u x b l = .established ↔
      u = .established ∧ (x = .established ∨ b = .established ∨ l = .established) := by
  cases u <;> simp [prohibited, withinScope, either]

theorem wrong_subject (u x b l : FactStatus) (h : u ≠ .established) :
    prohibited.expected u x b l = .undetermined := by
  simp [prohibited, withinScope, h]

example : qualified.expected .established .established (fun _ => .established) = .established ∧
    prohibited.expected .established .negated .negated .established = .established := by decide

/-- 第34条第3款。分开输出保密规范的适用与涉密成果对外审批的触发。 -/
@[legal_model] def secrecy : LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_018", "2017-04-27"⟩ 34 "3"
       "测绘成果属于国家秘密的，适用保密法律、行政法规的规定；需要对外提供的，按照国务院和中央军事委员会规定的审批程序执行。"
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.pending "moj-168" "中华人民共和国测绘成果管理条例", "2006-09-01", 18, "1"⟩,
       "对外提供属于国家秘密的测绘成果，应当按照国务院和中央军事委员会规定的审批程序，报国务院测绘行政主管部门或者省、自治区、直辖市人民政府测绘行政主管部门审批；测绘行政主管部门在审批前，应当征求军队有关部门的意见。"⟩,
       .companionNorm, "第十八条明确对外提供的对象为涉密成果。另有审批要求须另查。"⟩]
     conclusion := "涉密即适用保密规范，涉密且需对外提供才触发这里核对的涉密审批。"
     scopeNote := "只判触发，不判实际批准、其他审批或可否公开。"
     externalFacts := ["成果密级认定、对外提供需要。"] },
   fun secret external => (secret, secret.and external)⟩

theorem external_review (s e : FactStatus) :
    (secrecy.expected s e).2 = .established ↔ s = .established ∧ e = .established :=
  FactStatus.and_eq_established_iff s e

/-! ### 第36条：无偿提供义务、无偿使用许可与有偿使用 -/

@[legal_model, legal_non_action] inductive Purpose where
  | decision | defence | service
  deriving DecidableEq

@[legal_model] def purposes : LegalModel (List Purpose) :=
  ⟨{ source := .inEdition ⟨"cn_04_018", "2017-04-27"⟩ 36 "1"
       "用于政府决策、国防建设和公共服务的"
     methods := [.literal]
     conclusion := "所列用途满足任一项即可。"
     scopeNote := "只核用途，成果类别另核。" },
   [.decision, .defence, .service]⟩

@[legal_model] def purposesTerms : LegalModel.EnumerationMapping purposes where
  entries := [("政府决策", [.decision]),
    ("国防建设", [.defence]),
    ("公共服务", [.service])]

@[legal_model] def supply :
    LegalModel (FactStatus → FactStatus → (Purpose → FactStatus) → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_018", "2017-04-27"⟩ 36 "1"
       "基础测绘成果和国家投资完成的其他测绘成果，用于政府决策、国防建设和公共服务的，应当无偿提供。"
     methods := [.literal]
     conclusion := "两类成果之一用于列明用途之一，应当无偿提供。"
     scopeNote := "基础成果不另要求国家投资。无偿不免除保密要求。"
     externalFacts := ["是否基础成果、是否国家投资完成及各项用途。两者可兼具。"] },
   fun basic invested use => (basic.or invested).and
     ((purposes.expected.map use).foldr FactStatus.or .negated)⟩

theorem supply_iff (b o : FactStatus) (u : Purpose → FactStatus) :
    supply.expected b o u = .established ↔
      (b = .established ∨ o = .established) ∧
      (u .decision = .established ∨ u .defence = .established ∨ u .service = .established) := by
  simp [supply, purposes, FactStatus.and_eq_established_iff, either]

@[legal_model, legal_non_action] inductive UserGroup where
  | central | local | department | military
  deriving DecidableEq

@[legal_model] def users : LegalModel (List UserGroup) :=
  ⟨{ source := .inEdition ⟨"cn_04_018", "2017-04-27"⟩ 36 "2"
       "各级人民政府及有关部门和军队"
     methods := [.literal]
     conclusion := "任一类使用主体均须另查公共利益需要。"
     scopeNote := "各级包含中央与地方，军队按本款核定，不限定为某一具名组织。" },
   [.central, .local, .department, .military]⟩

@[legal_model] def usersTerms : LegalModel.EnumerationMapping users where
  entries := [("各级人民政府", [.central, .local]),
    ("有关部门", [.department]),
    ("军队", [.military])]

@[legal_model, legal_organization_use] def userRefs : OrganizationReferences usersTerms :=
  ⟨fun
    | .central => some (.organization stateCouncilOrgId)
    | .local => some (.organizationType CnLaw.Semantics.Constitution.LocalOrgans.localGovernmentType)
    | .department | .military => none⟩

@[legal_model, legal_non_action] inductive Need where
  | disaster | emergency | security | otherPublic
  deriving DecidableEq

@[legal_model] def needs : LegalModel (List Need) :=
  ⟨{ source := .inEdition ⟨"cn_04_018", "2017-04-27"⟩ 36 "2"
       "因防灾减灾、应对突发事件、维护国家安全等公共利益的需要"
     methods := [.literal]
     conclusion := "保留其他经核定的公共利益需要。"
     scopeNote := "未列举的用途不自动满足公益要求。" },
   [.disaster, .emergency, .security, .otherPublic]⟩

@[legal_model] def needsTerms : LegalModel.EnumerationMapping needs where
  entries := [("防灾减灾", [.disaster]),
    ("应对突发事件", [.emergency]),
    ("维护国家安全", [.security]),
    ("等公共利益的需要", [.otherPublic])]

/-- 对同一次使用核实主体与需要。 -/
@[legal_model] structure UseFacts where
  group : UserGroup → FactStatus
  need : Need → FactStatus

/-- 输入第一款判断。依次返回第二款的无偿使用许可和剩余有偿路径。 -/
@[legal_model] def residual : LegalModel (FactStatus → UseFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_018", "2017-04-27"⟩ 36 "2"
       "除前款规定情形外，测绘成果依法实行有偿使用制度。但是，各级人民政府及有关部门和军队因防灾减灾、应对突发事件、维护国家安全等公共利益的需要，可以无偿使用。"
     supporting := [⟨supply.reading.source, .relatedProvision, "先排除应当无偿提供的情形。"⟩]
     methods := [.literal]
     conclusion := "第一款以外，列明主体因公共利益需要可以无偿使用，其余适用有偿制度。"
     scopeNote := "许可不等同于强制无偿提供。只查费用规则，不判断实际收费。"
     externalFacts := ["第一款结论、各类主体及各项公共利益需要。"] },
   fun duty f =>
     let eligible := ((users.expected.map f.group).foldr FactStatus.or .negated).and
       ((needs.expected.map f.need).foldr FactStatus.or .negated)
     (duty.not.and eligible, duty.not.and eligible.not)⟩

theorem exception_iff (f : UseFacts) :
    (residual.expected .negated f).1 = .established ↔
      (f.group .central = .established ∨ f.group .local = .established ∨ f.group .department = .established ∨
        f.group .military = .established) ∧
      (f.need .disaster = .established ∨ f.need .emergency = .established ∨
        f.need .security = .established ∨ f.need .otherPublic = .established) := by
  simp [residual, users, needs, FactStatus.not, FactStatus.established_and,
    FactStatus.and_eq_established_iff, either]

theorem priority (f : UseFacts) :
    residual.expected .established f = (.negated, .negated) := by
  simp [residual, FactStatus.not, FactStatus.and]

theorem paid_iff (d : FactStatus) (f : UseFacts) :
    (residual.expected d f).2 = .established ↔ d = .negated ∧
      ((∀ g, f.group g = .negated) ∨ (∀ n, f.need n = .negated)) := by
  have neg (x : FactStatus) : x.not = .established ↔ x = .negated := by cases x <;> decide
  have fail (x y : FactStatus) : x.and y = .negated ↔ x = .negated ∨ y = .negated := by
    cases x <;> cases y <;> decide
  have groups : (∀ g, f.group g = .negated) ↔ f.group .central = .negated ∧ f.group .local = .negated ∧
      f.group .department = .negated ∧ f.group .military = .negated :=
    ⟨fun h => ⟨h _, h _, h _, h _⟩, by rintro ⟨a,b,c,e⟩ x; cases x <;> assumption⟩
  have reasons : (∀ n, f.need n = .negated) ↔ f.need .disaster = .negated ∧
      f.need .emergency = .negated ∧ f.need .security = .negated ∧
      f.need .otherPublic = .negated :=
    ⟨fun h => ⟨h _, h _, h _, h _⟩, by rintro ⟨a,b,c,e⟩ x; cases x <;> assumption⟩
  simp [residual, users, needs, FactStatus.and_eq_established_iff, neg, fail,
    FactStatus.or_eq_negated_iff, groups, reasons]

/-- 涉密且需对外提供的基础成果，即便用于国防建设，费用条件也不代替审批。 -/
theorem free_still_reviewed (u : Purpose → FactStatus) (h : u .defence = .established) :
    supply.expected .established .negated u = .established ∧
      (secrecy.expected .established .established).2 = .established :=
  ⟨(supply_iff _ _ _).2 ⟨.inl rfl, .inr (.inl h)⟩, rfl⟩

/-- 对照条例第19条第1款。财政投资、国家机关决策和社会公益性事业按条例独立核实。 -/
@[legal_model] def regulationSupply :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "moj-168" "中华人民共和国测绘成果管理条例", "2006-09-01", 19, "1"⟩,
       "基础测绘成果和财政投资完成的其他测绘成果，用于国家机关决策和社会公益性事业的，应当无偿提供。"⟩
     methods := [.literal]
     conclusion := "本款将两类成果与两种用途交叉限定。"
     scopeNote := "仅比较第一款的无偿提供义务，不由此排除第二款许可。"
     externalFacts := ["基础成果、是否财政投资完成、国家机关决策、社会公益性事业。"] },
   fun basic fiscal decision welfare => (basic.or fiscal).and (decision.or welfare)⟩

/-- 合成对照：国防建设若未归入条例任一用途，两处第一款的触发结果不同。 -/
theorem defence_comparison (u : Purpose → FactStatus) (h : u .defence = .established) :
    supply.expected .established .negated u = .established ∧
      regulationSupply.expected .established .negated .negated .negated = .negated :=
  ⟨(supply_iff _ _ _).2 ⟨.inl rfl, .inr (.inl h)⟩, rfl⟩

/-! ### 第37条：同一批重要地理信息数据的公布程序 -/

@[legal_model, legal_non_action] inductive Publisher where
  | council | authorized
  deriving DecidableEq

@[legal_model] def publishers : LegalModel (List Publisher) :=
  ⟨{ source := .inEdition ⟨"cn_04_018", "2017-04-27"⟩ 37 "1"
       "由国务院或者国务院授权的部门公布。"
     methods := [.literal]
     conclusion := "国务院可自行公布，也可以授权部门公布。"
     scopeNote := "授权部门须核实对该数据的授权，不因参与会商取得权限。" },
   [.council, .authorized]⟩

@[legal_model] def publishersTerms : LegalModel.EnumerationMapping publishers where
  entries := [("国务院", [.council]),
    ("国务院授权的部门", [.authorized])]

@[legal_model, legal_organization_use] def publisherRefs : OrganizationReferences publishersTerms :=
  ⟨fun
    | .council => some (.organization stateCouncilOrgId)
    | .authorized => none⟩

/-- 各项相对于同一次报批核定，后补会商不能充作报批前会商。
数据重要性与地域为适用条件，公布事实按批准后的实际发布者区分。 -/
@[legal_model] structure Release where
  importantInArea : FactStatus
  reviewedBeforeSubmission : FactStatus
  departmentsBeforeSubmission : FactStatus
  militaryBeforeSubmission : FactStatus
  councilApprovedSubmission : FactStatus
  issuedAfterApproval : Publisher → FactStatus

@[legal_model] def publication : LegalModel (Release → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_018", "2017-04-27"⟩ 37 "1"
       "中华人民共和国领域和中华人民共和国管辖的其他海域的位置、高程、深度、面积、长度等重要地理信息数据，由国务院测绘地理信息主管部门审核，并与国务院其他有关部门、军队测绘部门会商后，报国务院批准，由国务院或者国务院授权的部门公布。"
     methods := [.literal]
     conclusion := "报批前须经国务院测绘地理信息主管部门审核并与两方会商，报国务院批准后由法定主体公布。"
     scopeNote := "限领域及其他管辖海域的重要数据。不将列举的数据类型自动视作重要，不另设两方会商先后。"
     externalFacts := ["重要性与地域、审核、两方会商和报批的先后、国务院批准及其后公布主体与授权。"] },
   fun r =>
     let issued := (publishers.expected.map r.issuedAfterApproval).foldr FactStatus.or .negated
     if r.councilApprovedSubmission.not.and issued = .established then .undetermined
     else withinScope r.importantInArea (FactStatus.all
     [r.reviewedBeforeSubmission, r.departmentsBeforeSubmission, r.militaryBeforeSubmission,
      r.councilApprovedSubmission, issued])⟩

theorem publication_iff (r : Release) :
    publication.expected r = .established ↔
      r.importantInArea = .established ∧ r.reviewedBeforeSubmission = .established ∧
      r.departmentsBeforeSubmission = .established ∧ r.militaryBeforeSubmission = .established ∧
      r.councilApprovedSubmission = .established ∧
      (r.issuedAfterApproval .council = .established ∨
       r.issuedAfterApproval .authorized = .established) := by
  cases hc : r.councilApprovedSubmission <;> by_cases h : r.importantInArea = .established <;>
    simp [publication, withinScope, publishers, h, hc, FactStatus.all,
      FactStatus.and_eq_established_iff, either, FactStatus.not] <;> split <;> simp_all [FactStatus.and_eq_established_iff, either]

theorem consultation_matters (m : FactStatus) :
    publication.expected ⟨.established, .established, .established, m, .established,
      fun | .council => .negated | .authorized => .established⟩ = m := by
  cases m <;> rfl

/-! ### 第43条：工程确实无法避开永久性测量标志时的手续 -/

/-- 仅判断审批触发。未触发不能反推免除避让义务。 -/
@[legal_model] def trigger : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_018", "2017-04-27"⟩ 43 "1"
       "进行工程建设，应当避开永久性测量标志；确实无法避开，需要拆迁永久性测量标志或者使永久性测量标志失去使用效能的，应当经省、自治区、直辖市人民政府测绘地理信息主管部门批准；涉及军用控制点的，应当征得军队测绘部门的同意。所需迁建费用由工程建设单位承担。"
     methods := [.literal]
     conclusion := "确实无法避开且需拆迁或致使失效时须省级主管部门批准，涉及军用控制点另需军队测绘部门同意。"
     scopeNote := "工程建设中的永久性测量标志，只核审批，不判断迁建费用或实际许可效力。"
     externalFacts := ["无法避开、拆迁需要、失效后果、是否涉及军用控制点、省级批准与军方同意。"] },
   fun unavoidable move disable => unavoidable.and (move.or disable)⟩

@[legal_model] def clearances :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨trigger.reading, fun applicable provincial military consent =>
    withinScope applicable (provincial.and (military.not.or consent))⟩

theorem trigger_iff (a m d : FactStatus) :
    trigger.expected a m d = .established ↔
      a = .established ∧ (m = .established ∨ d = .established) := by
  simp only [trigger, FactStatus.and_eq_established_iff, either]

theorem military_consent (p c : FactStatus) :
    clearances.expected .established p .established c = .established ↔
      p = .established ∧ c = .established := by
  cases p <;> cases c <;> decide

theorem uncertain_point (p : FactStatus) :
    clearances.expected .established p .undetermined .negated = p.and .undetermined ∧
    clearances.expected .established p .undetermined .established = p := by
  cases p <;> decide

@[legal_model] def basicMarkAuthority : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "moj-469" "中华人民共和国测量标志保护条例", "2011-01-08", 19, "1.1"⟩,
       "（一）拆迁基础性测量标志或者使基础性测量标志失去使用效能的，由国务院测绘行政主管部门或者省、自治区、直辖市人民政府管理测绘工作的部门批准；"⟩
     methods := [.literal]
     conclusion := "基础性标志的批准机关按条例文字为中央或省级主管部门。"
     scopeNote := "仅核机关选项，不适用于部门专用标志，不判断现实权限承继。"
     externalFacts := ["已触发手续的基础性标志及两级主管部门批准事实。"] },
   fun central provincial => central.or provincial⟩

/-- 同一非军用基础性标志，只有中央批准时两处机关条件分离。 -/
theorem central_only (a m d : FactStatus) (h : trigger.expected a m d = .established) :
    basicMarkAuthority.expected .established .negated = .established ∧
    clearances.expected (trigger.expected a m d) .negated .negated .undetermined = .negated := by
  rw [h]
  decide

example : trigger.expected .established .negated .established = .established ∧
    clearances.expected .established .established .negated .undetermined = .established := by
  decide

/-! 法源回归：单看计算结果无法发现条号错移或机关引用脱落。 -/
example :
    [approval.reading.source, cooperation.reading.source, requirements.reading.source,
     prohibited.reading.source, secrecy.reading.source, purposes.reading.source,
     supply.reading.source, users.reading.source, needs.reading.source, residual.reading.source,
     publishers.reading.source, publication.reading.source, trigger.reading.source].map
      (fun s => (s.provision.article, s.provision.paragraph)) =
    [(8,"1"), (8,"2"), (27,"2"), (29,"1"), (34,"3"), (36,"1"), (36,"1"),
     (36,"2"), (36,"2"), (36,"2"), (37,"1"), (37,"1"), (43,"1")] := rfl

example : requirements.reading.supporting.map
    (fun s => (s.source.provision.article, s.source.provision.paragraph)) =
    [(27,"2.1"), (27,"2.2"), (27,"2.3"), (27,"2.4")] := rfl

example : secrecy.reading.supporting.map (fun s => s.source.provision.article) = [18] ∧
    regulationSupply.reading.source.provision.article = 19 ∧
    basicMarkAuthority.reading.source.provision.article = 19 := ⟨rfl, rfl, rfl⟩

example : userRefs.referent .central = some (.organization stateCouncilOrgId) ∧
    userRefs.referent .local =
      some (.organizationType CnLaw.Semantics.Constitution.LocalOrgans.localGovernmentType) ∧
    publisherRefs.referent .council = some (.organization stateCouncilOrgId) :=
  ⟨rfl, rfl, rfl⟩

/-! ### 逐条原文—规则机器核验投影 -/

@[legal_model, legal_non_action] inductive AccessClause where
  | art8Para1ForeignApproval
  | art8Para2ForeignCooperation
  | art27Para1QualificationSystem
  | art27Para2QualificationStem
  | art27Item1LegalPerson
  | art27Item2TechStaff
  | art27Item3EquipFacilities
  | art27Item4QualitySecurityArchives
  | art29Para1ProhibitedConduct
  | art29Para2BiddingRequirement
  | art29Para3NoProjectTransfer
  | art34Para1PublicEdition
  | art34Para2CustodyAndAccess
  | art34Para3StateSecretApproval
  | art34Para4SecretClassification
  | art36Para1FreeSupplyDuty
  | art36Para2PaidUseRule
  | art36Para2PublicInterestFreeUse
  | art36Para3MeasuresByStateCouncil
  | art37Para1ImportantDataScope
  | art37Para1PublicationProcedure
  | art43Para1PermanentMarkerAvoidance
  deriving DecidableEq

@[legal_model] def art8Para1Model : LegalModel (List AccessClause) :=
  approval.reading.source.literalModel
    "外国组织或个人在领域及其他管辖海域从事测绘须经国务院测绘主管部门会同军队测绘部门批准并守法。"
    "仅核对第 8 条第 1 款。"
    [.art8Para1ForeignApproval]
@[legal_model] def art8Para1Map : LegalModel.EnumerationMapping art8Para1Model :=
  art8Para1Model.mapSingleExplicit
    "外国的组织或者个人在中华人民共和国领域和中华人民共和国管辖的其他海域从事测绘活动，应当经国务院测绘地理信息主管部门会同军队测绘部门批准，并遵守中华人民共和国有关法律、行政法规的规定"
    [.art8Para1ForeignApproval]
@[norm_projection] def art8Para1Projection : LegalModel.EnumerationProjection art8Para1Model :=
  art8Para1Map.statement .permission "外国的组织或者个人"
    (decode := art8Para1Map.decodeExact
      "经国务院测绘地理信息主管部门会同军队测绘部门批准后，可以在中华人民共和国领域和中华人民共和国管辖的其他海域从事测绘活动，并遵守中华人民共和国有关法律、行政法规的规定"
      "外国的组织或者个人在中华人民共和国领域和中华人民共和国管辖的其他海域从事测绘活动，应当经国务院测绘地理信息主管部门会同军队测绘部门批准，并遵守中华人民共和国有关法律、行政法规的规定")
    (prerequisites := ["在中华人民共和国领域和中华人民共和国管辖的其他海域从事测绘活动"])
    (territorialScope := some "中华人民共和国领域和中华人民共和国管辖的其他海域")

@[legal_model] def art8Para2Model : LegalModel (List AccessClause) :=
  cooperation.reading.source.literalModel
    "外国组织或个人在中华人民共和国领域从事测绘须与中方合作并不得涉密或危害国家安全。"
    "仅核对第 8 条第 2 款。"
    [.art8Para2ForeignCooperation]
@[legal_model] def art8Para2Map : LegalModel.EnumerationMapping art8Para2Model :=
  art8Para2Model.mapSingleExplicit
    "外国的组织或者个人在中华人民共和国领域从事测绘活动，应当与中华人民共和国有关部门或者单位合作进行，并不得涉及国家秘密和危害国家安全"
    [.art8Para2ForeignCooperation]
@[norm_projection] def art8Para2Projection : LegalModel.EnumerationProjection art8Para2Model :=
  art8Para2Map.statement .duty "外国的组织或者个人"
    (decode := art8Para2Map.decodeExact
      "与中华人民共和国有关部门或者单位合作进行，并不得涉及国家秘密和危害国家安全"
      "外国的组织或者个人在中华人民共和国领域从事测绘活动，应当与中华人民共和国有关部门或者单位合作进行，并不得涉及国家秘密和危害国家安全")
    (prerequisites := ["在中华人民共和国领域从事测绘活动"])
    (territorialScope := some "中华人民共和国领域")

@[legal_model] def art27Para1Model : LegalModel (List AccessClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_018", "2017-04-27"⟩ 27 "1"
    "国家对从事测绘活动的单位实行测绘资质管理制度。").literalModel
    "国家对从事测绘活动的单位实行测绘资质管理制度。"
    "仅核对第 27 条第 1 款。"
    [.art27Para1QualificationSystem]
@[legal_model] def art27Para1Map : LegalModel.EnumerationMapping art27Para1Model :=
  art27Para1Model.mapSingleExplicit "国家对从事测绘活动的单位实行测绘资质管理制度" [.art27Para1QualificationSystem]
@[norm_projection] def art27Para1Projection : LegalModel.EnumerationProjection art27Para1Model :=
  art27Para1Map.statement .other "国家"
    (decode := art27Para1Map.decodeExact
      "对从事测绘活动的单位实行测绘资质管理制度"
      "国家对从事测绘活动的单位实行测绘资质管理制度")

@[legal_model] def art27Para2StemModel : LegalModel (List AccessClause) :=
  requirements.reading.source.literalModel
    "从事测绘活动的单位须具备法定条件并依法取得相应等级测绘资质证书。"
    "仅核对第 27 条第 2 款统领句。"
    [.art27Para2QualificationStem]
@[legal_model] def art27Para2StemMap : LegalModel.EnumerationMapping art27Para2StemModel :=
  art27Para2StemModel.mapSingleExplicit
    "从事测绘活动的单位应当具备下列条件，并依法取得相应等级的测绘资质证书，方可从事测绘活动"
    [.art27Para2QualificationStem]
@[norm_projection] def art27Para2StemProjection : LegalModel.EnumerationProjection art27Para2StemModel :=
  art27Para2StemMap.statement .duty "从事测绘活动的单位"
    (decode := art27Para2StemMap.decodeExact
      "具备法定条件，并依法取得相应等级的测绘资质证书，方可从事测绘活动"
      "从事测绘活动的单位应当具备下列条件，并依法取得相应等级的测绘资质证书，方可从事测绘活动")
    (prerequisites := ["从事测绘活动"])

@[legal_model] def art27Para2ItemsModel : LegalModel (List AccessClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_018", "2017-04-27"⟩ 27 "2"
    "从事测绘活动的单位应当具备下列条件，并依法取得相应等级的测绘资质证书，方可从事测绘活动：\n（一）有法人资格；\n（二）有与从事的测绘活动相适应的专业技术人员；\n（三）有与从事的测绘活动相适应的技术装备和设施；\n（四）有健全的技术和质量保证体系、安全保障措施、信息安全保密管理制度以及测绘成果和资料档案管理制度。").literalModel
    "第 27 条第 2 款四项列明从事测绘活动单位的法定条件。"
    "核对第 27 条第 2 款全部四项全文。"
    [.art27Item1LegalPerson, .art27Item2TechStaff,
     .art27Item3EquipFacilities, .art27Item4QualitySecurityArchives]
@[legal_model] def art27Para2ItemsMap : LegalModel.EnumerationMapping art27Para2ItemsModel :=
  art27Para2ItemsModel.mapAtoms [
    ("（一）有法人资格", .art27Item1LegalPerson),
    ("（二）有与从事的测绘活动相适应的专业技术人员", .art27Item2TechStaff),
    ("（三）有与从事的测绘活动相适应的技术装备和设施", .art27Item3EquipFacilities),
    ("（四）有健全的技术和质量保证体系、安全保障措施、信息安全保密管理制度以及测绘成果和资料档案管理制度", .art27Item4QualitySecurityArchives)
  ]

@[legal_model] def art29Para1Model : LegalModel (List AccessClause) :=
  prohibited.reading.source.literalModel
    "测绘单位不得超越资质范围、借名或出借名义从事测绘活动。"
    "仅核对第 29 条第 1 款。"
    [.art29Para1ProhibitedConduct]
@[legal_model] def art29Para1Map : LegalModel.EnumerationMapping art29Para1Model :=
  art29Para1Model.mapSingleExplicit
    "测绘单位不得超越资质等级许可的范围从事测绘活动，不得以其他测绘单位的名义从事测绘活动，不得允许其他单位以本单位的名义从事测绘活动"
    [.art29Para1ProhibitedConduct]
@[norm_projection] def art29Para1Projection : LegalModel.EnumerationProjection art29Para1Model :=
  art29Para1Map.statement .prohibition "测绘单位"
    (decode := art29Para1Map.decodeExact
      "不得超越资质等级许可的范围从事测绘活动，不得以其他测绘单位的名义从事测绘活动，不得允许其他单位以本单位的名义从事测绘活动"
      "测绘单位不得超越资质等级许可的范围从事测绘活动，不得以其他测绘单位的名义从事测绘活动，不得允许其他单位以本单位的名义从事测绘活动")

@[legal_model] def art29Para2Model : LegalModel (List AccessClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_018", "2017-04-27"⟩ 29 "2"
    "测绘项目实行招投标的，测绘项目的招标单位应当依法在招标公告或者投标邀请书中对测绘单位资质等级作出要求，不得让不具有相应测绘资质等级的单位中标，不得让测绘单位低于测绘成本中标。").literalModel
    "测绘项目招标单位须在公告或邀请书中明确资质要求且不得违法授标。"
    "仅核对第 29 条第 2 款。"
    [.art29Para2BiddingRequirement]
@[legal_model] def art29Para2Map : LegalModel.EnumerationMapping art29Para2Model :=
  art29Para2Model.mapSingleExplicit
    "测绘项目实行招投标的，测绘项目的招标单位应当依法在招标公告或者投标邀请书中对测绘单位资质等级作出要求，不得让不具有相应测绘资质等级的单位中标，不得让测绘单位低于测绘成本中标"
    [.art29Para2BiddingRequirement]
@[norm_projection] def art29Para2Projection : LegalModel.EnumerationProjection art29Para2Model :=
  art29Para2Map.statement .duty "测绘项目的招标单位"
    (decode := art29Para2Map.decodeExact
      "依法在招标公告或者投标邀请书中对测绘单位资质等级作出要求，不得让不具有相应测绘资质等级的单位中标，不得让测绘单位低于测绘成本中标"
      "测绘项目实行招投标的，测绘项目的招标单位应当依法在招标公告或者投标邀请书中对测绘单位资质等级作出要求，不得让不具有相应测绘资质等级的单位中标，不得让测绘单位低于测绘成本中标")
    (prerequisites := ["测绘项目实行招投标"])

@[legal_model] def art29Para3Model : LegalModel (List AccessClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_018", "2017-04-27"⟩ 29 "3"
    "中标的测绘单位不得向他人转让测绘项目。").literalModel
    "中标的测绘单位不得向他人转让测绘项目。"
    "仅核对第 29 条第 3 款。"
    [.art29Para3NoProjectTransfer]
@[legal_model] def art29Para3Map : LegalModel.EnumerationMapping art29Para3Model :=
  art29Para3Model.mapSingleExplicit "中标的测绘单位不得向他人转让测绘项目" [.art29Para3NoProjectTransfer]
@[norm_projection] def art29Para3Projection : LegalModel.EnumerationProjection art29Para3Model :=
  art29Para3Map.statement .prohibition "中标的测绘单位"
    (decode := art29Para3Map.decodeExact
      "不得向他人转让测绘项目"
      "中标的测绘单位不得向他人转让测绘项目")

@[legal_model] def art34Para1Model : LegalModel (List AccessClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_018", "2017-04-27"⟩ 34 "1"
    "县级以上人民政府测绘地理信息主管部门应当积极推进公众版测绘成果的加工和编制工作，通过提供公众版测绘成果、保密技术处理等方式，促进测绘成果的社会化应用。").literalModel
    "县级以上主管部门推进公众版测绘成果加工编制并促进社会化应用。"
    "仅核对第 34 条第 1 款。"
    [.art34Para1PublicEdition]
@[legal_model] def art34Para1Map : LegalModel.EnumerationMapping art34Para1Model :=
  art34Para1Model.mapSingleExplicit
    "县级以上人民政府测绘地理信息主管部门应当积极推进公众版测绘成果的加工和编制工作，通过提供公众版测绘成果、保密技术处理等方式，促进测绘成果的社会化应用"
    [.art34Para1PublicEdition]
@[norm_projection] def art34Para1Projection : LegalModel.EnumerationProjection art34Para1Model :=
  art34Para1Map.statement .duty "县级以上人民政府测绘地理信息主管部门"
    (decode := art34Para1Map.decodeExact
      "积极推进公众版测绘成果的加工和编制工作，通过提供公众版测绘成果、保密技术处理等方式，促进测绘成果的社会化应用"
      "县级以上人民政府测绘地理信息主管部门应当积极推进公众版测绘成果的加工和编制工作，通过提供公众版测绘成果、保密技术处理等方式，促进测绘成果的社会化应用")

@[legal_model] def art34Para2Model : LegalModel (List AccessClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_018", "2017-04-27"⟩ 34 "2"
    "测绘成果保管单位应当采取措施保障测绘成果的完整和安全，并按照国家有关规定向社会公开和提供利用。").literalModel
    "测绘成果保管单位保障成果完整安全并依规向社会公开和提供利用。"
    "仅核对第 34 条第 2 款。"
    [.art34Para2CustodyAndAccess]
@[legal_model] def art34Para2Map : LegalModel.EnumerationMapping art34Para2Model :=
  art34Para2Model.mapSingleExplicit
    "测绘成果保管单位应当采取措施保障测绘成果的完整和安全，并按照国家有关规定向社会公开和提供利用"
    [.art34Para2CustodyAndAccess]
@[norm_projection] def art34Para2Projection : LegalModel.EnumerationProjection art34Para2Model :=
  art34Para2Map.statement .duty "测绘成果保管单位"
    (decode := art34Para2Map.decodeExact
      "采取措施保障测绘成果的完整和安全，并按照国家有关规定向社会公开和提供利用"
      "测绘成果保管单位应当采取措施保障测绘成果的完整和安全，并按照国家有关规定向社会公开和提供利用")

@[legal_model] def art34Para3Model : LegalModel (List AccessClause) :=
  secrecy.reading.source.literalModel
    "涉密测绘成果适用保密法并按国务院和中央军委规定审批后方可对外提供。"
    "仅核对第 34 条第 3 款。"
    [.art34Para3StateSecretApproval]
@[legal_model] def art34Para3Map : LegalModel.EnumerationMapping art34Para3Model :=
  art34Para3Model.mapSingleExplicit
    "测绘成果属于国家秘密的，适用保密法律、行政法规的规定；需要对外提供的，按照国务院和中央军事委员会规定的审批程序执行"
    [.art34Para3StateSecretApproval]
@[norm_projection] def art34Para3Projection : LegalModel.EnumerationProjection art34Para3Model :=
  art34Para3Map.statement .other "测绘成果保管单位等"
    (decode := art34Para3Map.decodeExact
      "测绘成果属于国家秘密的，适用保密法律、行政法规的规定；需要对外提供的，按照国务院和中央军事委员会规定的审批程序执行"
      "测绘成果属于国家秘密的，适用保密法律、行政法规的规定；需要对外提供的，按照国务院和中央军事委员会规定的审批程序执行")
    (prerequisites := ["测绘成果属于国家秘密", "需要对外提供"])

@[legal_model] def art34Para4Model : LegalModel (List AccessClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_018", "2017-04-27"⟩ 34 "4"
    "测绘成果的秘密范围和秘密等级，应当依照保密法律、行政法规的规定，按照保障国家秘密安全、促进地理信息共享和应用的原则确定并及时调整、公布。").literalModel
    "测绘成果的秘密范围和秘密等级依法确定并及时调整公布。"
    "仅核对第 34 条第 4 款。"
    [.art34Para4SecretClassification]
@[legal_model] def art34Para4Map : LegalModel.EnumerationMapping art34Para4Model :=
  art34Para4Model.mapSingleExplicit
    "测绘成果的秘密范围和秘密等级，应当依照保密法律、行政法规的规定，按照保障国家秘密安全、促进地理信息共享和应用的原则确定并及时调整、公布"
    [.art34Para4SecretClassification]
@[norm_projection] def art34Para4Projection : LegalModel.EnumerationProjection art34Para4Model :=
  art34Para4Map.statement .duty "国家保密行政管理部门等"
    (decode := art34Para4Map.decodeExact
      "依照保密法律、行政法规的规定，按照保障国家秘密安全、促进地理信息共享和应用的原则确定并及时调整、公布测绘成果的秘密范围和秘密等级"
      "测绘成果的秘密范围和秘密等级，应当依照保密法律、行政法规的规定，按照保障国家秘密安全、促进地理信息共享和应用的原则确定并及时调整、公布")

@[legal_model] def art36Para1Model : LegalModel (List AccessClause) :=
  supply.reading.source.literalModel
    "基础测绘成果和国家投资完成的其他测绘成果用于法定三类用途的应当无偿提供。"
    "仅核对第 36 条第 1 款。"
    [.art36Para1FreeSupplyDuty]
@[legal_model] def art36Para1Map : LegalModel.EnumerationMapping art36Para1Model :=
  art36Para1Model.mapSingleExplicit
    "基础测绘成果和国家投资完成的其他测绘成果，用于政府决策、国防建设和公共服务的，应当无偿提供"
    [.art36Para1FreeSupplyDuty]
@[norm_projection] def art36Para1Projection : LegalModel.EnumerationProjection art36Para1Model :=
  art36Para1Map.statement .duty "测绘成果提供单位"
    (decode := art36Para1Map.decodeExact
      "无偿提供基础测绘成果和国家投资完成的其他测绘成果"
      "基础测绘成果和国家投资完成的其他测绘成果，用于政府决策、国防建设和公共服务的，应当无偿提供")
    (prerequisites := ["用于政府决策、国防建设和公共服务"])

@[legal_model] def art36Para2PaidModel : LegalModel (List AccessClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_018", "2017-04-27"⟩ 36 "2"
    "除前款规定情形外，测绘成果依法实行有偿使用制度。").literalModel
    "除第 36 条第 1 款情形外测绘成果依法实行有偿使用制度。"
    "仅核对第 36 条第 2 款第 1 句。"
    [.art36Para2PaidUseRule]
@[legal_model] def art36Para2PaidMap : LegalModel.EnumerationMapping art36Para2PaidModel :=
  art36Para2PaidModel.mapSingleExplicit "除前款规定情形外，测绘成果依法实行有偿使用制度" [.art36Para2PaidUseRule]

@[legal_model] def art36Para2FreeModel : LegalModel (List AccessClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_018", "2017-04-27"⟩ 36 "2"
    "但是，各级人民政府及有关部门和军队因防灾减灾、应对突发事件、维护国家安全等公共利益的需要，可以无偿使用。").literalModel
    "各级人民政府及有关部门和军队因列明公共利益需要可以无偿使用测绘成果。"
    "仅核对第 36 条第 2 款第 2 句。"
    [.art36Para2PublicInterestFreeUse]
@[legal_model] def art36Para2FreeMap : LegalModel.EnumerationMapping art36Para2FreeModel :=
  art36Para2FreeModel.mapSingleExplicit
    "但是，各级人民政府及有关部门和军队因防灾减灾、应对突发事件、维护国家安全等公共利益的需要，可以无偿使用"
    [.art36Para2PublicInterestFreeUse]
@[norm_projection] def art36Para2FreeProjection : LegalModel.EnumerationProjection art36Para2FreeModel :=
  art36Para2FreeMap.statement .permission "各级人民政府及有关部门和军队"
    (decode := art36Para2FreeMap.decodeExact
      "可以无偿使用测绘成果"
      "但是，各级人民政府及有关部门和军队因防灾减灾、应对突发事件、维护国家安全等公共利益的需要，可以无偿使用")
    (prerequisites := ["因防灾减灾、应对突发事件、维护国家安全等公共利益的需要"])
    (exceptions := ["前款规定情形除外"])

@[legal_model] def art36Para3Model : LegalModel (List AccessClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_018", "2017-04-27"⟩ 36 "3"
    "测绘成果使用的具体办法由国务院规定。").literalModel
    "测绘成果使用的具体办法由国务院规定。"
    "仅核对第 36 条第 3 款。"
    [.art36Para3MeasuresByStateCouncil]
@[legal_model] def art36Para3Map : LegalModel.EnumerationMapping art36Para3Model :=
  art36Para3Model.mapSingleExplicit "测绘成果使用的具体办法由国务院规定" [.art36Para3MeasuresByStateCouncil]
@[norm_projection] def art36Para3Projection : LegalModel.EnumerationProjection art36Para3Model :=
  art36Para3Map.statement .other "国务院"
    (decode := art36Para3Map.decodeExact
      "规定测绘成果使用的具体办法"
      "测绘成果使用的具体办法由国务院规定")

@[legal_model] def art37Para1ScopeModel : LegalModel (List AccessClause) :=
  publication.reading.source.literalModel
    "第 37 条规范中华人民共和国领域和管辖其他海域的重要地理信息数据。"
    "仅核对第 37 条第 1 款数据范围前段。"
    [.art37Para1ImportantDataScope]
@[legal_model] def art37Para1ScopeMap : LegalModel.EnumerationMapping art37Para1ScopeModel :=
  art37Para1ScopeModel.mapSingleExplicit
    "中华人民共和国领域和中华人民共和国管辖的其他海域的位置、高程、深度、面积、长度等重要地理信息数据"
    [.art37Para1ImportantDataScope]

@[legal_model] def art37Para1ProcModel : LegalModel (List AccessClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_018", "2017-04-27"⟩ 37 "1"
    "由国务院测绘地理信息主管部门审核，并与国务院其他有关部门、军队测绘部门会商后，报国务院批准，由国务院或者国务院授权的部门公布。").literalModel
    "重要地理信息数据经审核会商后报国务院批准并由国务院或其授权部门公布。"
    "仅核对第 37 条第 1 款审核批准公布程序段。"
    [.art37Para1PublicationProcedure]
@[legal_model] def art37Para1ProcMap : LegalModel.EnumerationMapping art37Para1ProcModel :=
  art37Para1ProcModel.mapSingleExplicit
    "由国务院测绘地理信息主管部门审核，并与国务院其他有关部门、军队测绘部门会商后，报国务院批准，由国务院或者国务院授权的部门公布"
    [.art37Para1PublicationProcedure]
@[norm_projection] def art37Para1ProcProjection : LegalModel.EnumerationProjection art37Para1ProcModel :=
  art37Para1ProcMap.statement .procedure "国务院测绘地理信息主管部门"
    (decode := art37Para1ProcMap.decodeExact
      "审核重要地理信息数据，并与国务院其他有关部门、军队测绘部门会商后，报国务院批准，由国务院或者国务院授权的部门公布"
      "由国务院测绘地理信息主管部门审核，并与国务院其他有关部门、军队测绘部门会商后，报国务院批准，由国务院或者国务院授权的部门公布")
    (prerequisites := ["涉及中华人民共和国领域和中华人民共和国管辖的其他海域的位置、高程、深度、面积、长度等重要地理信息数据"])

@[legal_model] def art43Para1Model : LegalModel (List AccessClause) :=
  trigger.reading.source.literalModel
    "工程建设应当避开永久性测量标志，确无法避开须经审批、涉军用控制点须征得军方同意并承担迁建费用。"
    "仅核对第 43 条第 1 款。"
    [.art43Para1PermanentMarkerAvoidance]
@[legal_model] def art43Para1Map : LegalModel.EnumerationMapping art43Para1Model :=
  art43Para1Model.mapSingleExplicit
    "进行工程建设，应当避开永久性测量标志；确实无法避开，需要拆迁永久性测量标志或者使永久性测量标志失去使用效能的，应当经省、自治区、直辖市人民政府测绘地理信息主管部门批准；涉及军用控制点的，应当征得军队测绘部门的同意。所需迁建费用由工程建设单位承担"
    [.art43Para1PermanentMarkerAvoidance]
@[norm_projection] def art43Para1Projection : LegalModel.EnumerationProjection art43Para1Model :=
  art43Para1Map.statement .duty "工程建设单位"
    (decode := art43Para1Map.decodeExact
      "进行工程建设应当避开永久性测量标志；确实无法避开，需要拆迁永久性测量标志或者使永久性测量标志失去使用效能的，应当经省、自治区、直辖市人民政府测绘地理信息主管部门批准；涉及军用控制点的，应当征得军队测绘部门的同意。所需迁建费用由工程建设单位承担"
      "进行工程建设，应当避开永久性测量标志；确实无法避开，需要拆迁永久性测量标志或者使永久性测量标志失去使用效能的，应当经省、自治区、直辖市人民政府测绘地理信息主管部门批准；涉及军用控制点的，应当征得军队测绘部门的同意。所需迁建费用由工程建设单位承担")
    (prerequisites := ["进行工程建设"])
    (exceptions := ["确实无法避开"])

end CnLaw.Semantics.SurveyingMapping.Access
