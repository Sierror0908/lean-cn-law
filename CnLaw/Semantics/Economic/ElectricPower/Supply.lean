import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国电力法》供电营业、设施安全与损害赔偿
2018-12-29 第三次修正并施行。国家市场监督管理总局公布的正文
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_c219d97d97a348d9b08b36c3a8a2485e.html

第25、26条核营业区和服务对象，第28、29条分别核质量、连续供电和通知，
第54条核开工前条件，第59、60条区分两类损害。一次只核同一主体和同一事件。
事实三值分别表示证实、否定、未核定。外部证据冲突的单项事实须填未核定。
-/

namespace CnLaw.Semantics.ElectricPower.Supply
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取的确证条件"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定的确证条件"]
private theorem absent (a : FactStatus) : a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "只有上下文确证才返回给定分支的值"]
private def withinScope (context value : FactStatus) : FactStatus :=
  if context = .established then value else .undetermined

@[legal_auxiliary "条件分支返回确证的充要条件"]
private theorem scope_iff (a b : FactStatus) :
    withinScope a b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

@[legal_model, legal_non_action] inductive Factor where
  | grid | reasonable | other
  deriving DecidableEq

@[legal_model] def factors : LegalModel (List Factor) :=
  ⟨{ source := .inEdition ⟨"cn_05_025", "2018-12-29"⟩ 25 "2"
      "供电营业区的划分，应当考虑电网的结构和供电合理性等因素。"
     methods := [.literal]
     conclusion := "两项必须考虑，等因素保留其他相关因素。"
     scopeNote := "不预设其他因素的具体清单。" },
   [.grid, .reasonable, .other]⟩

@[legal_model] def factorsTerms : LegalModel.EnumerationMapping factors where
  entries := [("电网的结构", [.grid]), ("供电合理性", [.reasonable]), ("等因素", [.other])]

/-- 前两项是划分时分别考虑两项因素的事实。返回明列因素均已考虑、机构数符合一机构配置。 -/
@[legal_model] def division := LegalModel.mk
  { source := .inEdition ⟨"cn_05_025", "2018-12-29"⟩ 25 "2"
      "一个供电营业区内只设立一个供电营业机构。"
    supporting := [⟨factors.reading.source, .relatedProvision, "划分须考虑的因素。"⟩]
    methods := [.literal]
    conclusion := "分别核对电网结构和供电合理性。对已划定营业区，按一个机构核验配置。"
    scopeNote := "等因素未封闭。不把零机构等同重复设立，也不从数量认定许可有效。"
    externalFacts := ["两因素的考虑情况、区内设立的供电营业机构总数，缺数用 none。"] }
  fun (grid reasonable : FactStatus) (count : Option Nat) =>
    (grid.and reasonable, match count with
      | none => FactStatus.undetermined
      | some n => FactStatus.ofBool (decide (n = 1)))

theorem division_iff (g r : FactStatus) (n : Option Nat) :
    division.expected g r n = (.established, .established) ↔
      (g = .established ∧ r = .established) ∧ n = some 1 := by
  cases n with
  | none => simp [division]
  | some n =>
    by_cases h : n = 1 <;> simp [division, FactStatus.and_eq_established_iff, FactStatus.ofBool, h]

theorem count_edges (g r : FactStatus) (k : Nat) :
    (division.expected g r none).2 = .undetermined ∧
    (division.expected g r (some 0)).2 = .negated ∧
    (division.expected g r (some 1)).2 = .established ∧
    (division.expected g r (some (k + 2))).2 = .negated := by
  have h : k + 2 ≠ 1 := by omega
  simp [division, FactStatus.ofBool, h]

@[legal_model, legal_non_action] inductive LicenceMatter where
  | creation | change
  deriving DecidableEq

@[legal_model] def matters : LegalModel (List LicenceMatter) :=
  ⟨{ source := .inEdition ⟨"cn_05_025", "2018-12-29"⟩ 25 "3"
      "供电营业区的设立、变更，由供电企业提出申请，电力管理部门依据职责和管理权限，会同同级有关部门审查批准后，发给《电力业务许可证》。"
     methods := [.literal]
     conclusion := "设立和变更均须经过本句程序。"
     scopeNote := "只区分营业区申请事项，不涉及其他电力业务。" },
   [.creation, .change]⟩

@[legal_model] def mattersTerms : LegalModel.EnumerationMapping matters where
  entries := [("设立", [.creation]), ("变更", [.change])]

/-- 按同一设立或变更申请的办理过程核查。各时间关系均相对实际办理步骤。 -/
@[legal_model] structure Licence where
  supplierApplied : FactStatus
  departmentCompetent : FactStatus
  jointReviewAndApprovalAfterApplication : FactStatus
  issuedAfterApproval : FactStatus

@[legal_model] def licence := LegalModel.mk
  { source := matters.reading.source
    methods := [.literal]
    conclusion := "设立和变更同查供电企业申请、电力管理部门权限、会同同级有关部门审查批准及批后发证。"
    scopeNote := "核验办理程序是否完整，不推断证照无效。"
    externalFacts := ["申请人资格及申请、职责权限、联合审查批准及其与申请和发证的先后。"] }
  fun (f : Licence) => f.supplierApplied.and (f.departmentCompetent.and
    (f.jointReviewAndApprovalAfterApplication.and f.issuedAfterApproval))

theorem licence_iff (f : Licence) :
    licence.expected f = .established ↔ f.supplierApplied = .established ∧
      f.departmentCompetent = .established ∧
      f.jointReviewAndApprovalAfterApplication = .established ∧
      f.issuedAfterApproval = .established := by
  simp only [licence, FactStatus.and_eq_established_iff]

example : licence.expected ⟨.established, .established, .established, .negated⟩ = .negated := by decide

@[legal_model, legal_non_action] inductive Party where
  | unit | individual
  deriving DecidableEq

@[legal_model] def applicants : LegalModel (List Party) :=
  ⟨{ source := .inEdition ⟨"cn_05_025", "2018-12-29"⟩ 26 "1"
       "不得违反国家规定对其营业区内申请用电的单位和个人拒绝供电。"
     methods := [.literal]
     conclusion := "单位和个人同受拒供禁令保护。"
     scopeNote := "还须在本区申请并核实违反国家规定。" },
   [.unit, .individual]⟩

@[legal_model] def applicantsTerms : LegalModel.EnumerationMapping applicants where
  entries := [("单位", [.unit]), ("个人", [.individual])]

/-- 对同一相对人分别核用户身份和申请行为，两者可以并存。 -/
@[legal_model] def service := LegalModel.mk
  { source := applicants.reading.source
    supporting := [⟨.inEdition ⟨"cn_05_025", "2018-12-29"⟩ 26 "1"
      "供电营业区内的供电营业机构，对本营业区内的用户有按照国家规定供电的义务；",
      .relatedProvision, "首句确定机构和用户范围。"⟩]
    methods := [.literal]
    conclusion := "区内用户触发按国家规定供电的义务。区内申请人遭拒，仍须核对是否违反国家规定。"
    scopeNote := "仅对该区供电营业机构判断。单位和个人均可申请，不要求已是用户。"
    externalFacts := ["机构身份、相对人是否在本区、用户身份、申请、拒供及违反国家规定的事实。"] }
  fun (office localParty user applied refused contrary : FactStatus) =>
    (withinScope office (localParty.and user),
     withinScope office (localParty.and (applied.and (refused.and contrary))))

theorem service_iff (o l u a r c : FactStatus) :
    ((service.expected o l u a r c).1 = .established ↔
      o = .established ∧ l = .established ∧ u = .established) ∧
    ((service.expected o l u a r c).2 = .established ↔
      o = .established ∧ l = .established ∧ a = .established ∧
      r = .established ∧ c = .established) := by
  simp [service, scope_iff, FactStatus.and_eq_established_iff]

theorem new_applicant (c : FactStatus) :
    service.expected .established .established .negated .established .established c =
      (.negated, c) := by cases c <;> rfl

/-- 分别输出国家标准未达标和公用供电设施所致质量问题未及时处理。 -/
@[legal_model] def quality := LegalModel.mk
  { source := .inEdition ⟨"cn_05_025", "2018-12-29"⟩ 28 "1"
      "供电企业应当保证供给用户的供电质量符合国家标准。对公用供电设施引起的供电质量问题，应当及时处理。"
    methods := [.literal]
    conclusion := "保证达标与及时处理义务分别检验。后者须有公用供电设施引起的质量问题。"
    scopeNote := "仅查供电企业向用户供电，不裁定特殊质量要求。"
    externalFacts := ["主体与供电关系、国家标准符合性、公用供电设施所致问题、及时处理情况。"] }
  fun (supplier meets publicProblem timely : FactStatus) =>
    (withinScope supplier meets.not, withinScope supplier (publicProblem.and timely.not))

theorem quality_iff (s m p t : FactStatus) :
    ((quality.expected s m p t).1 = .established ↔ s = .established ∧ m = .negated) ∧
    ((quality.expected s m p t).2 = .established ↔
      s = .established ∧ p = .established ∧ t = .negated) := by
  simp [quality, scope_iff, FactStatus.and_eq_established_iff, absent]

/-- 需要中断供电的原因类别。“等”仅容纳经核定适用的其他原因。 -/
@[legal_model, legal_non_action] inductive Reason where
  | maintenance | lawfulRestriction | unlawfulUse | otherCovered
  deriving DecidableEq

@[legal_model] def reasons : LegalModel (List Reason) :=
  ⟨{ source := .inEdition ⟨"cn_05_025", "2018-12-29"⟩ 29 "1"
      "因供电设施检修、依法限电或者用户违法用电等原因，需要中断供电时，供电企业应当按照国家有关规定事先通知用户。"
     methods := [.literal]
     conclusion := "检修、依法限电、用户违法用电为明列原因，等保留其他有依据的原因。"
     scopeNote := "不把未知原因推定为其他适用原因。" },
   [.maintenance, .lawfulRestriction, .unlawfulUse, .otherCovered]⟩

@[legal_model] def reasonTerms : LegalModel.EnumerationMapping reasons where
  entries := [("供电设施检修", [.maintenance]), ("依法限电", [.lawfulRestriction]),
    ("用户违法用电", [.unlawfulUse]), ("等", [.otherCovered])]

/-- 每项事实表示该原因确实使本次中断成为必要，允许多因并存。 -/
@[legal_model] def notice := LegalModel.mk
  { source := reasons.reading.source
    methods := [.literal]
    conclusion := "任一适用原因导致需要中断即触发按规定事先通知的要求。实际中断另核。"
    scopeNote := "通知义务本身不授予停电权。具体通知方式与时限另查。"
    externalFacts := ["供电企业身份、各原因是否导致需要中断供电。"] }
  fun (supplier : FactStatus) (need : Reason → FactStatus) =>
    withinScope supplier ((need .maintenance).or ((need .lawfulRestriction).or
      ((need .unlawfulUse).or (need .otherCovered))))

theorem notice_iff (s : FactStatus) (n : Reason → FactStatus) :
    notice.expected s n = .established ↔ s = .established ∧
      ∃ r ∈ reasons.expected, n r = .established := by
  simp [notice, scope_iff, either, reasons]

@[legal_model] def continuity := LegalModel.mk
  { source := .inEdition ⟨"cn_05_025", "2018-12-29"⟩ 29 "1"
      "供电企业在发电、供电系统正常的情况下，应当连续向用户供电，不得中断。"
    methods := [.literal]
    conclusion := "发电和供电系统均正常时核出连续供电要求。"
    scopeNote := "只核首句前提，不从系统异常推定可任意停电。"
    externalFacts := ["供电企业身份、发电和供电系统是否正常。"] }
  fun (supplier generation supply : FactStatus) => withinScope supplier (generation.and supply)

theorem continuity_iff (s g p : FactStatus) :
    continuity.expected s g p = .established ↔
      s = .established ∧ g = .established ∧ p = .established := by
  simp only [continuity, scope_iff, FactStatus.and_eq_established_iff]

/-- 两句的触发事实可以同时成立，不能用检修抹去首句，或用系统正常抹去通知。 -/
theorem maintenance_overlap (n : Reason → FactStatus) (h : n .maintenance = .established) :
    continuity.expected .established .established .established = .established ∧
    notice.expected .established n = .established := by
  exact ⟨rfl, (notice_iff _ _).2 ⟨rfl, .maintenance, by decide, h⟩⟩

@[legal_model] def operators : LegalModel (List Party) :=
  ⟨{ source := .inEdition ⟨"cn_05_025", "2018-12-29"⟩ 54 "1"
      "任何单位和个人需要在依法划定的电力设施保护区内进行可能危及电力设施安全的作业时，应当经电力管理部门批准并采取安全措施后，方可进行作业。"
     methods := [.literal]
     conclusion := "作业主体同时包括单位和个人。"
     scopeNote := "仅限本条的保护区作业，不以申请用电为条件。" },
   [.unit, .individual]⟩

@[legal_model] def operatorsTerms : LegalModel.EnumerationMapping operators where
  entries := [("单位", [.unit]), ("个人", [.individual])]

/-- 对拟开展的作业，先核是否触发本条，再核开工前两项条件。 -/
@[legal_model] def works := LegalModel.mk
  { source := operators.reading.source
    methods := [.literal]
    conclusion := "依法划定区内可能危及安全的作业，须在作业前既有电力管理部门批准又有安全措施。"
    scopeNote := "任何单位和个人均适用。区外或无此风险时不依此条判断能否开工。"
    externalFacts := ["拟作业地点是否在依法划定的区内、可能危险、开工前批准及安全措施。"] }
  fun (inZone risk approvedBefore protectedBefore : FactStatus) =>
    let applies := inZone.and risk
    (applies, withinScope applies (approvedBefore.and protectedBefore))

theorem works_iff (z r a p : FactStatus) :
    (works.expected z r a p).2 = .established ↔
      (z = .established ∧ r = .established) ∧ a = .established ∧ p = .established := by
  simp only [works, scope_iff, FactStatus.and_eq_established_iff]

theorem approval_alone (p : FactStatus) :
    works.expected .established .established .established p = (.established, p) ∧
    works.expected .negated .established .established p = (.negated, .undetermined) := by
  cases p <;> decide

/-- 同一供电企业对同一用户。损失须分别归因于相应违反行为。 -/
@[legal_model] structure SupplyLoss where
  supplier : FactStatus
  meetsStandard : FactStatus
  qualityLoss : FactStatus
  need : Reason → FactStatus
  interrupted : FactStatus
  priorNotice : FactStatus
  noticeLoss : FactStatus

/-- 损失归因与已否定的违反事实相冲突时，保留未决。 -/
@[legal_model] def linkedLoss (breach loss : FactStatus) : FactStatus :=
  if breach = .negated ∧ loss = .established then .undetermined else breach.and loss

/-- 两条路径各自输出，不把一路的损失移到另一路。 -/
@[legal_model] def damages := LegalModel.mk
  { source := .inEdition ⟨"cn_05_025", "2018-12-29"⟩ 59 "2"
      "电力企业违反本法第二十八条、第二十九条第一款的规定，未保证供电质量或者未事先通知用户中断供电，给用户造成损失的，应当依法承担赔偿责任。"
    methods := [.literal, .systematic]
    conclusion := "分别核未达国家标准、应事先通知却未通知而中断供电。各自须给用户造成损失。"
    scopeNote := "只核供电企业作为电力企业的两项情形，不计算赔偿额，不判断其他质量义务或合同责任。"
    supporting := [⟨quality.reading.source, .relatedProvision, "取国家标准保证义务。"⟩,
      ⟨notice.reading.source, .relatedProvision, "先核是否需要按规定事先通知。"⟩]
    externalFacts := ["主体、国家标准符合性、需要中断的原因、实际中断、按规定事先通知情况及各自所致损失。"] }
  fun (f : SupplyLoss) =>
    let below := (quality.expected f.supplier f.meetsStandard .undetermined .undetermined).1
    let omission := (notice.expected f.supplier f.need).and (f.interrupted.and f.priorNotice.not)
    (withinScope f.supplier (linkedLoss below f.qualityLoss),
     withinScope f.supplier (linkedLoss omission f.noticeLoss))

theorem loss_iff (b l : FactStatus) :
    linkedLoss b l = .established ↔ b = .established ∧ l = .established := by
  cases b <;> cases l <;> decide

theorem damages_iff (f : SupplyLoss) :
    ((damages.expected f).1 = .established ↔
      f.supplier = .established ∧ f.meetsStandard = .negated ∧ f.qualityLoss = .established) ∧
    ((damages.expected f).2 = .established ↔
      f.supplier = .established ∧ (∃ r ∈ reasons.expected, f.need r = .established) ∧
      f.interrupted = .established ∧ f.priorNotice = .negated ∧ f.noticeLoss = .established) := by
  simp [damages, scope_iff, loss_iff, quality, absent, FactStatus.and_eq_established_iff,
    notice_iff, and_assoc]

theorem no_interruption (f : SupplyLoss) :
    (damages.expected { f with interrupted := .negated, noticeLoss := .established }).2 =
      .undetermined := by
  simp only [damages]
  cases f.supplier <;> cases notice.expected .established f.need <;> rfl

example : damages.expected ⟨.established, .negated, .negated,
    fun r => if r = .maintenance then .established else .negated,
    .established, .negated, .established⟩ = (.negated, .established) := by decide

/-- 第60条第二款列举的是事故原因，不能用损害发生后的行为替代。 -/
@[legal_model, legal_non_action] inductive Cause where
  | forceMajeure | userFault
  deriving DecidableEq

@[legal_model] def causes : LegalModel (List Cause) :=
  ⟨{ source := .inEdition ⟨"cn_05_025", "2018-12-29"⟩ 60 "2"
      "电力运行事故由下列原因之一造成的，电力企业不承担赔偿责任："
     methods := [.literal]
     conclusion := "两项均要求该事由造成电力运行事故，任一项成立即可。"
     scopeNote := "仅列第二款免责原因。第三人的过错不直接列入。"
     supporting := [
       ⟨.inEdition ⟨"cn_05_025", "2018-12-29"⟩ 60 "2.1" "（一）不可抗力；",
        .relatedProvision, "第一项事故原因。"⟩,
       ⟨.inEdition ⟨"cn_05_025", "2018-12-29"⟩ 60 "2.2" "（二）用户自身的过错。",
        .relatedProvision, "第二项事故原因。"⟩] },
   [.forceMajeure, .userFault]⟩

@[legal_model] def causeTerms : LegalModel.EnumerationMapping causes where
  entries := [("不可抗力", [.forceMajeure]), ("用户自身的过错", [.userFault])]

/-- 单独判断第二款原因。输入是各项是否已达到造成该事故的程度。 -/
@[legal_model] def excusingCause := LegalModel.mk
  { source := causes.reading.source
    methods := [.literal]
    conclusion := "任一项已证实即命中原因条件，两项均排除才能否定。"
    scopeNote := "单独的原因判断不确认企业身份、受害人或损害。"
    supporting := causes.reading.supporting
    externalFacts := ["各项与事故的因果关系，混合原因的法律评价未明时保留未决。"] }
  fun (cause : Cause → FactStatus) => (cause .forceMajeure).or (cause .userFault)

@[legal_model, legal_non_action] inductive Victim where
  | user | thirdParty
  deriving DecidableEq

@[legal_model] def victims : LegalModel (List Victim) :=
  ⟨{ source := .inEdition ⟨"cn_05_025", "2018-12-29"⟩ 60 "1"
      "因电力运行事故给用户或者第三人造成损害的，电力企业应当依法承担赔偿责任。"
     methods := [.literal]
     conclusion := "因事故受损的用户与第三人都在第一款范围内。"
     scopeNote := "不同受害人分别核定损害与因果关系。" },
   [.user, .thirdParty]⟩

@[legal_model] def victimsTerms : LegalModel.EnumerationMapping victims where
  entries := [("用户", [.user]), ("第三人", [.thirdParty])]

/-- 仅在第一款事实证实后输出赔偿成立或依第二款免责。 -/
@[legal_model] def accident := LegalModel.mk
  { source := victims.reading.source
    methods := [.literal, .systematic]
    conclusion := "电力企业就电力运行事故所致用户或第三人损害承担赔偿责任，第二款任一原因成立则免责。"
    scopeNote := "主体或事故致害未确证时不作赔偿或免责结论。不判断第三款的反向赔偿。"
    supporting := [⟨causes.reading.source, .relatedProvision, "第二款统领两项原因。"⟩] ++
      causes.reading.supporting
    externalFacts := ["电力企业身份、电力运行事故是否给用户或第三人造成损害、两项事故原因。"] }
  fun (enterprise harm : FactStatus) (cause : Cause → FactStatus) =>
    withinScope (enterprise.and harm) (excusingCause.expected cause).not

theorem cause_iff (c : Cause → FactStatus) :
    excusingCause.expected c = .established ↔ ∃ x ∈ causes.expected, c x = .established := by
  simp [excusingCause, causes, either]

theorem liability_iff (e h : FactStatus) (c : Cause → FactStatus) :
    accident.expected e h c = .established ↔
      (e = .established ∧ h = .established) ∧
      c .forceMajeure = .negated ∧ c .userFault = .negated := by
  simp only [accident, scope_iff, FactStatus.and_eq_established_iff, absent,
    excusingCause, FactStatus.or_eq_negated_iff]

theorem exemption_iff (e h : FactStatus) (c : Cause → FactStatus) :
    accident.expected e h c = .negated ↔
      (e = .established ∧ h = .established) ∧ ∃ x ∈ causes.expected, c x = .established := by
  rw [← cause_iff]
  simp only [accident, withinScope, FactStatus.and_eq_established_iff]
  cases e <;> cases h <;> cases excusingCause.expected c <;> decide

theorem outside_case (e h : FactStatus) (c : Cause → FactStatus)
    (missing : e ≠ .established ∨ h ≠ .established) :
    accident.expected e h c = .undetermined := by
  simp only [accident, withinScope, FactStatus.and_eq_established_iff]
  split <;> simp_all

example : accident.expected .established .established
    (fun x => if x = .userFault then .undetermined else .negated) = .undetermined := by decide

-- 数值变异也会改动法条编号。独立核对主引及分项定位，防止计算不变却误引邻条。
example :
    ([factors.reading.source, division.reading.source, licence.reading.source,
      service.reading.source, quality.reading.source, continuity.reading.source,
      notice.reading.source, works.reading.source, damages.reading.source,
      accident.reading.source, excusingCause.reading.source] ++
      (service.reading.supporting ++ causes.reading.supporting).map (·.source)).map
        (fun s => (s.provision.article, s.provision.paragraph)) =
      [(25, "2"), (25, "2"), (25, "3"), (26, "1"), (28, "1"), (29, "1"),
       (29, "1"), (54, "1"), (59, "2"), (60, "1"), (60, "2"), (26, "1"),
       (60, "2.1"), (60, "2.2")] := by decide

/-! ## NormVerify 逐条原文—规则机器对照投影（第25、26、28、29、54、59、60条） -/

/-- 第25条第1款：供电企业在批准的供电营业区内向用户供电。 -/
@[legal_model, legal_non_action] inductive Art25p1Clause where
  | supplyInApprovedArea
  deriving DecidableEq, Repr

@[legal_model] def art25p1Scope : LegalModel (List Art25p1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_025", "2018-12-29"⟩ (.ordinary 25) "1"
    "供电企业在批准的供电营业区内向用户供电。").literalModel
    "供电企业在批准的供电营业区内向用户供电。"
    "对应第25条第1款。"
    [.supplyInApprovedArea]

@[legal_model] def art25p1Mapping : LegalModel.EnumerationMapping art25p1Scope :=
  art25p1Scope.mapSingle "供电企业在批准的供电营业区内向用户供电。"

@[norm_projection] def art25p1Projection :
    LegalModel.EnumerationProjection art25p1Scope :=
  art25p1Mapping.statement .duty "供电企业"
    (decode := art25p1Mapping.decodeExact
      "在批准的供电营业区内向用户供电"
      "供电企业在批准的供电营业区内向用户供电。")
    (prerequisites := ["在批准的供电营业区内"])

/-- 第25条第2款前句：供电营业区的划分应当考虑电网结构和供电合理性等因素。 -/
@[legal_model, legal_non_action] inductive Art25p2aClause where
  | considerGridAndReasonableness
  deriving DecidableEq, Repr

@[legal_model] def art25p2aScope : LegalModel (List Art25p2aClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_025", "2018-12-29"⟩ (.ordinary 25) "2"
    "供电营业区的划分，应当考虑电网的结构和供电合理性等因素。").literalModel
    "供电营业区的划分应当考虑电网的结构和供电合理性等因素。"
    "对应第25条第2款前句。"
    [.considerGridAndReasonableness]

@[legal_model] def art25p2aMapping : LegalModel.EnumerationMapping art25p2aScope :=
  art25p2aScope.mapSingle "供电营业区的划分，应当考虑电网的结构和供电合理性等因素。"

@[norm_projection] def art25p2aProjection :
    LegalModel.EnumerationProjection art25p2aScope :=
  art25p2aMapping.statement .duty "供电营业区的划分"
    (decode := art25p2aMapping.decodeExact
      "应当考虑电网的结构和供电合理性等因素"
      "供电营业区的划分，应当考虑电网的结构和供电合理性等因素。")

/-- 第25条第2款后句：一个供电营业区内只设立一个供电营业机构。 -/
@[legal_model, legal_non_action] inductive Art25p2bClause where
  | singleOfficePerArea
  deriving DecidableEq, Repr

@[legal_model] def art25p2bScope : LegalModel (List Art25p2bClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_025", "2018-12-29"⟩ (.ordinary 25) "2"
    "一个供电营业区内只设立一个供电营业机构。").literalModel
    "一个供电营业区内只设立一个供电营业机构。"
    "对应第25条第2款后句。"
    [.singleOfficePerArea]

@[legal_model] def art25p2bMapping : LegalModel.EnumerationMapping art25p2bScope :=
  art25p2bScope.mapSingle "一个供电营业区内只设立一个供电营业机构。"

@[norm_projection] def art25p2bProjection :
    LegalModel.EnumerationProjection art25p2bScope :=
  art25p2bMapping.statement .prohibition "供电营业区"
    (decode := art25p2bMapping.decodeExact
      "一个供电营业区内只设立一个供电营业机构"
      "一个供电营业区内只设立一个供电营业机构。")

/-- 第25条第3款前句：供电营业区设立变更申请、联审批准与发证（上游抽取省略「依据职责和管理权限」，该限定另作无投影字符映射，第25条诚实保留为部分覆盖）。 -/
@[legal_model, legal_non_action] inductive Art25p3aClause where
  | applyForSupplyArea
  | jointReviewAndLicense
  deriving DecidableEq, Repr

@[legal_model] def art25p3aScope : LegalModel (List Art25p3aClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_025", "2018-12-29"⟩ (.ordinary 25) "3"
    "供电营业区的设立、变更，由供电企业提出申请，电力管理部门依据职责和管理权限，会同同级有关部门审查批准后，发给《电力业务许可证》。").literalModel
    "供电营业区设立变更由供电企业申请，经电力管理部门会同同级有关部门审查批准后发证（不含上游抽取省略的权限限定）。"
    "仅核对第25条第3款前句上游抽取已提取的申请、联审批准与发证部分；「依据职责和管理权限」单独映射且不附投影。"
    [.applyForSupplyArea, .jointReviewAndLicense]

@[legal_model] def art25p3aMapping : LegalModel.EnumerationMapping art25p3aScope :=
  art25p3aScope.mapAtoms
    [("供电营业区的设立、变更，由供电企业提出申请，电力管理部门", .applyForSupplyArea),
     ("会同同级有关部门审查批准后，发给《电力业务许可证》。", .jointReviewAndLicense)]

theorem art25p3aMapping_decode_pinned :
    art25p3aMapping.decode "供电营业区的设立、变更，由供电企业提出申请，电力管理部门" = some [.applyForSupplyArea] ∧
    art25p3aMapping.decode "会同同级有关部门审查批准后，发给《电力业务许可证》。" = some [.jointReviewAndLicense] := by
  decide


@[norm_projection] def art25p3aProjection :
    LegalModel.EnumerationProjection art25p3aScope :=
  art25p3aMapping.statement .procedure "供电企业"
    (decode := fun text => do
      guard (text == "提出申请，电力管理部门会同同级有关部门审查批准后发给《电力业务许可证》")
      let a ← art25p3aMapping.decode "供电营业区的设立、变更，由供电企业提出申请，电力管理部门"
      let b ← art25p3aMapping.decode "会同同级有关部门审查批准后，发给《电力业务许可证》。"
      return a ++ b)
    (prerequisites := ["供电营业区的设立、变更"])

/-- 第25条第3款前句权限限定字符映射（上游抽取省略「依据职责和管理权限」，不附投影以防止支撑整条完整结论）。 -/
@[legal_model, legal_non_action] inductive Art25p3aCompetenceGapClause where
  | departmentCompetenceQualification
  deriving DecidableEq, Repr

@[legal_model] def art25p3aCompetenceGapScope : LegalModel (List Art25p3aCompetenceGapClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_025", "2018-12-29"⟩ (.ordinary 25) "3"
    "依据职责和管理权限").literalModel
    "电力管理部门审查批准供电营业区设立变更须依据职责和管理权限。"
    "仅补齐第25条第3款前句上游抽取省略的权限限定原文字符映射，待复核且不计完整核验。"
    [.departmentCompetenceQualification]

@[legal_model] def art25p3aCompetenceGapMapping :
    LegalModel.EnumerationMapping art25p3aCompetenceGapScope :=
  art25p3aCompetenceGapScope.mapSingle "依据职责和管理权限"

/-- 第25条第3款后句：国务院电力管理部门制定供电营业区设立变更具体办法。 -/
@[legal_model, legal_non_action] inductive Art25p3bClause where
  | formulateSupplyAreaRules
  deriving DecidableEq, Repr

@[legal_model] def art25p3bScope : LegalModel (List Art25p3bClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_025", "2018-12-29"⟩ (.ordinary 25) "3"
    "供电营业区设立、变更的具体办法，由国务院电力管理部门制定。").literalModel
    "供电营业区设立、变更的具体办法由国务院电力管理部门制定。"
    "对应第25条第3款后句。"
    [.formulateSupplyAreaRules]

@[legal_model] def art25p3bMapping : LegalModel.EnumerationMapping art25p3bScope :=
  art25p3bScope.mapSingle "供电营业区设立、变更的具体办法，由国务院电力管理部门制定。"

@[norm_projection] def art25p3bProjection :
    LegalModel.EnumerationProjection art25p3bScope :=
  art25p3bMapping.statement .authority "国务院电力管理部门"
    (decode := art25p3bMapping.decodeExact
      "制定供电营业区设立、变更的具体办法"
      "供电营业区设立、变更的具体办法，由国务院电力管理部门制定。")

/-- 第26条第1款前句：供电营业机构对本营业区内用户负按国家规定供电义务。 -/
@[legal_model, legal_non_action] inductive Art26p1aClause where
  | supplyUsersByStateRules
  deriving DecidableEq, Repr

@[legal_model] def art26p1aScope : LegalModel (List Art26p1aClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_025", "2018-12-29"⟩ (.ordinary 26) "1"
    "供电营业区内的供电营业机构，对本营业区内的用户有按照国家规定供电的义务").literalModel
    "供电营业区内的供电营业机构对本营业区内用户负按照国家规定供电的义务。"
    "对应第26条第1款前句。"
    [.supplyUsersByStateRules]

@[legal_model] def art26p1aMapping : LegalModel.EnumerationMapping art26p1aScope :=
  art26p1aScope.mapSingle "供电营业区内的供电营业机构，对本营业区内的用户有按照国家规定供电的义务"

@[norm_projection] def art26p1aProjection :
    LegalModel.EnumerationProjection art26p1aScope :=
  art26p1aMapping.statement .duty "供电营业机构"
    (decode := art26p1aMapping.decodeExact
      "按照国家规定供电"
      "供电营业区内的供电营业机构，对本营业区内的用户有按照国家规定供电的义务")
    (prerequisites := ["对本营业区内的用户"])

/-- 第26条第1款后句：不得违反国家规定对营业区内申请用电单位和个人拒绝供电。 -/
@[legal_model, legal_non_action] inductive Art26p1bClause where
  | banUnlawfulRefusalToSupply
  deriving DecidableEq, Repr

@[legal_model] def art26p1bScope : LegalModel (List Art26p1bClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_025", "2018-12-29"⟩ (.ordinary 26) "1"
    "不得违反国家规定对其营业区内申请用电的单位和个人拒绝供电。").literalModel
    "不得违反国家规定对其营业区内申请用电的单位和个人拒绝供电。"
    "对应第26条第1款后句。"
    [.banUnlawfulRefusalToSupply]

@[legal_model] def art26p1bMapping : LegalModel.EnumerationMapping art26p1bScope :=
  art26p1bScope.mapSingle "不得违反国家规定对其营业区内申请用电的单位和个人拒绝供电。"

@[norm_projection] def art26p1bProjection :
    LegalModel.EnumerationProjection art26p1bScope :=
  art26p1bMapping.statement .prohibition "供电营业机构"
    (decode := art26p1bMapping.decodeExact
      "不得违反国家规定对其营业区内申请用电的单位和个人拒绝供电"
      "不得违反国家规定对其营业区内申请用电的单位和个人拒绝供电。")

/-- 第26条第2款：申请新装、临时、增容、变更和终止用电依照规定程序办理手续。 -/
@[legal_model, legal_non_action] inductive Art26p2Clause where
  | followApplicationProcedures
  deriving DecidableEq, Repr

@[legal_model] def art26p2Scope : LegalModel (List Art26p2Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_025", "2018-12-29"⟩ (.ordinary 26) "2"
    "申请新装用电、临时用电、增加用电容量、变更用电和终止用电，应当依照规定的程序办理手续。").literalModel
    "申请新装、临时、增容、变更和终止用电应当依照规定的程序办理手续。"
    "对应第26条第2款。"
    [.followApplicationProcedures]

@[legal_model] def art26p2Mapping : LegalModel.EnumerationMapping art26p2Scope :=
  art26p2Scope.mapSingle "申请新装用电、临时用电、增加用电容量、变更用电和终止用电，应当依照规定的程序办理手续。"

@[norm_projection] def art26p2Projection :
    LegalModel.EnumerationProjection art26p2Scope :=
  art26p2Mapping.statement .duty "申请用电的单位和个人"
    (decode := art26p2Mapping.decodeExact
      "依照规定的程序办理手续"
      "申请新装用电、临时用电、增加用电容量、变更用电和终止用电，应当依照规定的程序办理手续。")
    (prerequisites := ["申请新装用电、临时用电、增加用电容量、变更用电和终止用电"])

/-- 第26条第3款：供电企业在营业场所公告程序制度收费标准并提供用户须知资料。 -/
@[legal_model, legal_non_action] inductive Art26p3Clause where
  | publishProceduresAndUserGuide
  deriving DecidableEq, Repr

@[legal_model] def art26p3Scope : LegalModel (List Art26p3Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_025", "2018-12-29"⟩ (.ordinary 26) "3"
    "供电企业应当在其营业场所公告用电的程序、制度和收费标准，并提供用户须知资料。").literalModel
    "供电企业应当在营业场所公告用电程序、制度和收费标准并提供用户须知资料。"
    "对应第26条第3款。"
    [.publishProceduresAndUserGuide]

@[legal_model] def art26p3Mapping : LegalModel.EnumerationMapping art26p3Scope :=
  art26p3Scope.mapSingle "供电企业应当在其营业场所公告用电的程序、制度和收费标准，并提供用户须知资料。"

@[norm_projection] def art26p3Projection :
    LegalModel.EnumerationProjection art26p3Scope :=
  art26p3Mapping.statement .duty "供电企业"
    (decode := art26p3Mapping.decodeExact
      "在其营业场所公告用电的程序、制度和收费标准，并提供用户须知资料"
      "供电企业应当在其营业场所公告用电的程序、制度和收费标准，并提供用户须知资料。")

/-- 第28条第1款前句：供电企业保证供给用户的供电质量符合国家标准。 -/
@[legal_model, legal_non_action] inductive Art28p1aClause where
  | guaranteeNationalPowerQuality
  deriving DecidableEq, Repr

@[legal_model] def art28p1aScope : LegalModel (List Art28p1aClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_025", "2018-12-29"⟩ (.ordinary 28) "1"
    "供电企业应当保证供给用户的供电质量符合国家标准。").literalModel
    "供电企业应当保证供给用户的供电质量符合国家标准。"
    "对应第28条第1款前句。"
    [.guaranteeNationalPowerQuality]

@[legal_model] def art28p1aMapping : LegalModel.EnumerationMapping art28p1aScope :=
  art28p1aScope.mapSingle "供电企业应当保证供给用户的供电质量符合国家标准。"

@[norm_projection] def art28p1aProjection :
    LegalModel.EnumerationProjection art28p1aScope :=
  art28p1aMapping.statement .duty "供电企业"
    (decode := art28p1aMapping.decodeExact
      "保证供给用户的供电质量符合国家标准"
      "供电企业应当保证供给用户的供电质量符合国家标准。")

/-- 第28条第1款后句：对公用供电设施引起的供电质量问题及时处理。 -/
@[legal_model, legal_non_action] inductive Art28p1bClause where
  | handlePublicFacilityQualityIssues
  deriving DecidableEq, Repr

@[legal_model] def art28p1bScope : LegalModel (List Art28p1bClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_025", "2018-12-29"⟩ (.ordinary 28) "1"
    "对公用供电设施引起的供电质量问题，应当及时处理。").literalModel
    "对公用供电设施引起的供电质量问题应当及时处理。"
    "对应第28条第1款后句。"
    [.handlePublicFacilityQualityIssues]

@[legal_model] def art28p1bMapping : LegalModel.EnumerationMapping art28p1bScope :=
  art28p1bScope.mapSingle "对公用供电设施引起的供电质量问题，应当及时处理。"

@[norm_projection] def art28p1bProjection :
    LegalModel.EnumerationProjection art28p1bScope :=
  art28p1bMapping.statement .duty "供电企业"
    (decode := art28p1bMapping.decodeExact
      "及时处理公用供电设施引起的供电质量问题"
      "对公用供电设施引起的供电质量问题，应当及时处理。")
    (prerequisites := ["对公用供电设施引起的供电质量问题"])

/-- 第28条第2款：用户对供电质量有特殊要求时根据必要性和电网可能提供相应电力。 -/
@[legal_model, legal_non_action] inductive Art28p2Clause where
  | meetSpecialQualityRequirements
  deriving DecidableEq, Repr

@[legal_model] def art28p2Scope : LegalModel (List Art28p2Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_025", "2018-12-29"⟩ (.ordinary 28) "2"
    "用户对供电质量有特殊要求的，供电企业应当根据其必要性和电网的可能，提供相应的电力。").literalModel
    "用户对供电质量有特殊要求时供电企业根据必要性和电网可能提供相应电力。"
    "对应第28条第2款。"
    [.meetSpecialQualityRequirements]

@[legal_model] def art28p2Mapping : LegalModel.EnumerationMapping art28p2Scope :=
  art28p2Scope.mapSingle "用户对供电质量有特殊要求的，供电企业应当根据其必要性和电网的可能，提供相应的电力。"

@[norm_projection] def art28p2Projection :
    LegalModel.EnumerationProjection art28p2Scope :=
  art28p2Mapping.statement .duty "供电企业"
    (decode := art28p2Mapping.decodeExact
      "根据必要性和电网的可能，提供相应的电力"
      "用户对供电质量有特殊要求的，供电企业应当根据其必要性和电网的可能，提供相应的电力。")
    (prerequisites := ["用户对供电质量有特殊要求"])

/-- 第29条第1款前句：发电、供电系统正常时连续供电不得中断。 -/
@[legal_model, legal_non_action] inductive Art29p1aClause where
  | supplyContinuouslyWhenNormal
  deriving DecidableEq, Repr

@[legal_model] def art29p1aScope : LegalModel (List Art29p1aClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_025", "2018-12-29"⟩ (.ordinary 29) "1"
    "供电企业在发电、供电系统正常的情况下，应当连续向用户供电，不得中断。").literalModel
    "供电企业在发电、供电系统正常的情况下应当连续向用户供电不得中断。"
    "对应第29条第1款前句。"
    [.supplyContinuouslyWhenNormal]

@[legal_model] def art29p1aMapping : LegalModel.EnumerationMapping art29p1aScope :=
  art29p1aScope.mapSingle "供电企业在发电、供电系统正常的情况下，应当连续向用户供电，不得中断。"

@[norm_projection] def art29p1aProjection :
    LegalModel.EnumerationProjection art29p1aScope :=
  art29p1aMapping.statement .duty "供电企业"
    (decode := art29p1aMapping.decodeExact
      "连续向用户供电，不得中断"
      "供电企业在发电、供电系统正常的情况下，应当连续向用户供电，不得中断。")
    (prerequisites := ["发电、供电系统正常"])

/-- 第29条第1款后句：因检修、依法限电或用户违法用电需要中断供电时事先通知用户。 -/
@[legal_model, legal_non_action] inductive Art29p1bClause where
  | notifyBeforePlannedInterruption
  deriving DecidableEq, Repr

@[legal_model] def art29p1bScope : LegalModel (List Art29p1bClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_025", "2018-12-29"⟩ (.ordinary 29) "1"
    "因供电设施检修、依法限电或者用户违法用电等原因，需要中断供电时，供电企业应当按照国家有关规定事先通知用户。").literalModel
    "因检修、依法限电或用户违法用电等原因需要中断供电时供电企业按规定事先通知用户。"
    "对应第29条第1款后句。"
    [.notifyBeforePlannedInterruption]

@[legal_model] def art29p1bMapping : LegalModel.EnumerationMapping art29p1bScope :=
  art29p1bScope.mapSingle
    "因供电设施检修、依法限电或者用户违法用电等原因，需要中断供电时，供电企业应当按照国家有关规定事先通知用户。"

@[norm_projection] def art29p1bProjection :
    LegalModel.EnumerationProjection art29p1bScope :=
  art29p1bMapping.statement .duty "供电企业"
    (decode := art29p1bMapping.decodeExact
      "按照国家有关规定事先通知用户"
      "因供电设施检修、依法限电或者用户违法用电等原因，需要中断供电时，供电企业应当按照国家有关规定事先通知用户。")
    (prerequisites := ["因供电设施检修、依法限电或者用户违法用电等原因需要中断供电"])
    (proceduralTiming := some "事先")

/-- 第29条第2款前句：用户对中断供电有异议可向电力管理部门投诉。 -/
@[legal_model, legal_non_action] inductive Art29p2aClause where
  | complainAboutInterruption
  deriving DecidableEq, Repr

@[legal_model] def art29p2aScope : LegalModel (List Art29p2aClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_025", "2018-12-29"⟩ (.ordinary 29) "2"
    "用户对供电企业中断供电有异议的，可以向电力管理部门投诉").literalModel
    "用户对供电企业中断供电有异议可以向电力管理部门投诉。"
    "对应第29条第2款前句。"
    [.complainAboutInterruption]

@[legal_model] def art29p2aMapping : LegalModel.EnumerationMapping art29p2aScope :=
  art29p2aScope.mapSingle "用户对供电企业中断供电有异议的，可以向电力管理部门投诉"

@[norm_projection] def art29p2aProjection :
    LegalModel.EnumerationProjection art29p2aScope :=
  art29p2aMapping.statement .right "用户"
    (decode := art29p2aMapping.decodeExact
      "向电力管理部门投诉"
      "用户对供电企业中断供电有异议的，可以向电力管理部门投诉")
    (prerequisites := ["对供电企业中断供电有异议"])

/-- 第29条第2款后句：受理投诉的电力管理部门依法处理。 -/
@[legal_model, legal_non_action] inductive Art29p2bClause where
  | handleInterruptionComplaint
  deriving DecidableEq, Repr

@[legal_model] def art29p2bScope : LegalModel (List Art29p2bClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_025", "2018-12-29"⟩ (.ordinary 29) "2"
    "受理投诉的电力管理部门应当依法处理。").literalModel
    "受理投诉的电力管理部门应当依法处理。"
    "对应第29条第2款后句。"
    [.handleInterruptionComplaint]

@[legal_model] def art29p2bMapping : LegalModel.EnumerationMapping art29p2bScope :=
  art29p2bScope.mapSingle "受理投诉的电力管理部门应当依法处理。"

@[norm_projection] def art29p2bProjection :
    LegalModel.EnumerationProjection art29p2bScope :=
  art29p2bMapping.statement .duty "受理投诉的电力管理部门"
    (decode := art29p2bMapping.decodeExact
      "依法处理投诉"
      "受理投诉的电力管理部门应当依法处理。")

/-- 第54条第1款：电力设施保护区内危及安全作业须经批准并采取安全措施。 -/
@[legal_model, legal_non_action] inductive Art54p1Clause where
  | obtainApprovalAndSafetyMeasures
  deriving DecidableEq, Repr

@[legal_model] def art54p1Scope : LegalModel (List Art54p1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_025", "2018-12-29"⟩ (.ordinary 54) "1"
    "任何单位和个人需要在依法划定的电力设施保护区内进行可能危及电力设施安全的作业时，应当经电力管理部门批准并采取安全措施后，方可进行作业。").literalModel
    "电力设施保护区内可能危及安全的作业须经电力管理部门批准并采取安全措施后方可进行。"
    "对应第54条第1款。"
    [.obtainApprovalAndSafetyMeasures]

@[legal_model] def art54p1Mapping : LegalModel.EnumerationMapping art54p1Scope :=
  art54p1Scope.mapSingle
    "任何单位和个人需要在依法划定的电力设施保护区内进行可能危及电力设施安全的作业时，应当经电力管理部门批准并采取安全措施后，方可进行作业。"

@[norm_projection] def art54p1Projection :
    LegalModel.EnumerationProjection art54p1Scope :=
  art54p1Mapping.statement .procedure "需要在依法划定的电力设施保护区内进行可能危及电力设施安全的作业的单位和个人"
    (decode := art54p1Mapping.decodeExact
      "应当经电力管理部门批准并采取安全措施后，方可进行作业"
      "任何单位和个人需要在依法划定的电力设施保护区内进行可能危及电力设施安全的作业时，应当经电力管理部门批准并采取安全措施后，方可进行作业。")
    (prerequisites := ["在依法划定的电力设施保护区内进行可能危及电力设施安全的作业"])

/-- 第59条第1款：违反供用电合同给对方造成损失依法承担赔偿责任。 -/
@[legal_model, legal_non_action] inductive Art59p1Clause where
  | compensateSupplyContractBreach
  deriving DecidableEq, Repr

@[legal_model] def art59p1Scope : LegalModel (List Art59p1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_025", "2018-12-29"⟩ (.ordinary 59) "1"
    "电力企业或者用户违反供用电合同，给对方造成损失的，应当依法承担赔偿责任。").literalModel
    "电力企业或者用户违反供用电合同给对方造成损失应当依法承担赔偿责任。"
    "对应第59条第1款。"
    [.compensateSupplyContractBreach]

@[legal_model] def art59p1Mapping : LegalModel.EnumerationMapping art59p1Scope :=
  art59p1Scope.mapSingle "电力企业或者用户违反供用电合同，给对方造成损失的，应当依法承担赔偿责任。"

@[norm_projection] def art59p1Projection :
    LegalModel.EnumerationProjection art59p1Scope :=
  art59p1Mapping.statement .penalty "电力企业或者用户"
    (decode := art59p1Mapping.decodeExact
      "依法承担赔偿责任"
      "电力企业或者用户违反供用电合同，给对方造成损失的，应当依法承担赔偿责任。")
    (prerequisites := ["违反供用电合同，给对方造成损失"])

/-- 第59条第2款：未保证供电质量或未事先通知中断供电致损赔偿责任。 -/
@[legal_model, legal_non_action] inductive Art59p2Clause where
  | compensateQualityOrNoticeLoss
  deriving DecidableEq, Repr

@[legal_model] def art59p2Scope : LegalModel (List Art59p2Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_025", "2018-12-29"⟩ (.ordinary 59) "2"
    "电力企业违反本法第二十八条、第二十九条第一款的规定，未保证供电质量或者未事先通知用户中断供电，给用户造成损失的，应当依法承担赔偿责任。").literalModel
    "电力企业违反第28条、第29条第1款规定给用户造成损失依法承担赔偿责任。"
    "对应第59条第2款。"
    [.compensateQualityOrNoticeLoss]

@[legal_model] def art59p2Mapping : LegalModel.EnumerationMapping art59p2Scope :=
  art59p2Scope.mapSingle
    "电力企业违反本法第二十八条、第二十九条第一款的规定，未保证供电质量或者未事先通知用户中断供电，给用户造成损失的，应当依法承担赔偿责任。"

@[norm_projection] def art59p2Projection :
    LegalModel.EnumerationProjection art59p2Scope :=
  art59p2Mapping.statement .penalty "电力企业"
    (decode := art59p2Mapping.decodeExact
      "依法承担赔偿责任"
      "电力企业违反本法第二十八条、第二十九条第一款的规定，未保证供电质量或者未事先通知用户中断供电，给用户造成损失的，应当依法承担赔偿责任。")
    (prerequisites := ["违反本法第二十八条、第二十九条第一款的规定，未保证供电质量或者未事先通知用户中断供电，给用户造成损失"])

/-- 第60条第1款：因电力运行事故给用户或第三人造成损害的赔偿责任。 -/
@[legal_model, legal_non_action] inductive Art60p1Clause where
  | compensatePowerAccidentHarm
  deriving DecidableEq, Repr

@[legal_model] def art60p1Scope : LegalModel (List Art60p1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_025", "2018-12-29"⟩ (.ordinary 60) "1"
    "因电力运行事故给用户或者第三人造成损害的，电力企业应当依法承担赔偿责任。").literalModel
    "因电力运行事故给用户或者第三人造成损害的电力企业依法承担赔偿责任。"
    "对应第60条第1款。"
    [.compensatePowerAccidentHarm]

@[legal_model] def art60p1Mapping : LegalModel.EnumerationMapping art60p1Scope :=
  art60p1Scope.mapSingle "因电力运行事故给用户或者第三人造成损害的，电力企业应当依法承担赔偿责任。"

@[norm_projection] def art60p1Projection :
    LegalModel.EnumerationProjection art60p1Scope :=
  art60p1Mapping.statement .penalty "电力企业"
    (decode := art60p1Mapping.decodeExact
      "依法承担赔偿责任"
      "因电力运行事故给用户或者第三人造成损害的，电力企业应当依法承担赔偿责任。")
    (prerequisites := ["因电力运行事故给用户或者第三人造成损害"])

/-- 第60条第2款：电力运行事故免责事由统领句（上游抽取省略两项列举原文，诚实保留为部分覆盖）。 -/
@[legal_model, legal_non_action] inductive Art60p2Clause where
  | exemptAccidentLiability
  deriving DecidableEq, Repr

@[legal_model] def art60p2Scope : LegalModel (List Art60p2Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_025", "2018-12-29"⟩ (.ordinary 60) "2"
    "电力运行事故由下列原因之一造成的，电力企业不承担赔偿责任：").literalModel
    "电力运行事故由不可抗力或用户自身过错之一造成的电力企业不承担赔偿责任。"
    "对应第60条第2款统领句抽取记录。"
    [.exemptAccidentLiability]

@[legal_model] def art60p2Mapping : LegalModel.EnumerationMapping art60p2Scope :=
  art60p2Scope.mapSingle "电力运行事故由下列原因之一造成的，电力企业不承担赔偿责任："

@[norm_projection] def art60p2Projection :
    LegalModel.EnumerationProjection art60p2Scope :=
  art60p2Mapping.statement .exemption "电力企业"
    (decode := art60p2Mapping.decodeExact
      "不承担赔偿责任"
      "电力运行事故由下列原因之一造成的，电力企业不承担赔偿责任：")
    (prerequisites := ["电力运行事故由不可抗力或用户自身的过错之一造成"])
    (exceptions := ["不可抗力", "用户自身的过错"])

/-- 第60条第2款两项列举原文完整字符映射。 -/
@[legal_model, legal_non_action] inductive Art60p2ItemLabel where
  | item1 | item2
  deriving DecidableEq, Repr

@[legal_model] def art60p2Item1Scope : LegalModel (List Art60p2ItemLabel) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_025", "2018-12-29"⟩ (.ordinary 60) "2.1"
    "（一）不可抗力；").literalModel
    "第60条第2款第1项完整列举原文。"
    "仅补齐原文字符映射。"
    [.item1]

@[legal_model] def art60p2Item1Mapping : LegalModel.EnumerationMapping art60p2Item1Scope :=
  art60p2Item1Scope.mapSingleExplicit "（一）不可抗力；" [.item1]

@[legal_model] def art60p2Item2Scope : LegalModel (List Art60p2ItemLabel) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_025", "2018-12-29"⟩ (.ordinary 60) "2.2"
    "（二）用户自身的过错。").literalModel
    "第60条第2款第2项完整列举原文。"
    "仅补齐原文字符映射。"
    [.item2]

@[legal_model] def art60p2Item2Mapping : LegalModel.EnumerationMapping art60p2Item2Scope :=
  art60p2Item2Scope.mapSingleExplicit "（二）用户自身的过错。" [.item2]

/-- 第60条第3款：因用户或第三人过错给电力企业或其他用户造成损害的赔偿责任。 -/
@[legal_model, legal_non_action] inductive Art60p3Clause where
  | compensateUserOrThirdPartyFault
  deriving DecidableEq, Repr

@[legal_model] def art60p3Scope : LegalModel (List Art60p3Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_025", "2018-12-29"⟩ (.ordinary 60) "3"
    "因用户或者第三人的过错给电力企业或者其他用户造成损害的，该用户或者第三人应当依法承担赔偿责任。").literalModel
    "因用户或者第三人过错给电力企业或其他用户造成损害的依法承担赔偿责任。"
    "对应第60条第3款。"
    [.compensateUserOrThirdPartyFault]

@[legal_model] def art60p3Mapping : LegalModel.EnumerationMapping art60p3Scope :=
  art60p3Scope.mapSingle "因用户或者第三人的过错给电力企业或者其他用户造成损害的，该用户或者第三人应当依法承担赔偿责任。"

@[norm_projection] def art60p3Projection :
    LegalModel.EnumerationProjection art60p3Scope :=
  art60p3Mapping.statement .penalty "用户或者第三人"
    (decode := art60p3Mapping.decodeExact
      "依法承担赔偿责任"
      "因用户或者第三人的过错给电力企业或者其他用户造成损害的，该用户或者第三人应当依法承担赔偿责任。")
    (prerequisites := ["因用户或者第三人的过错给电力企业或者其他用户造成损害"])

end CnLaw.Semantics.ElectricPower.Supply
