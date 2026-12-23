import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国文物保护法》工程、发掘与收藏的权限和程序
2024-11-08 第二次修订，2025-03-01 施行。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_65ed6618f18940419446ca4e4b23b5bf.html

第28、29、31条区分工程位置与保护方式，第42、44条核发掘程序，
第54、56、67条区分调拨、借用与民间收藏。按同一事项核对各环节，
事实矛盾时相应输入待核。通过某项检查不能推出已获全部许可。
-/

namespace CnLaw.Semantics.CulturalRelics.Protection
open CnLaw CnLaw.Organization

@[legal_auxiliary "仅在适用域已确认时返回计算结果，否则保留待核"]
private def scopedResult (scope result : FactStatus) : FactStatus :=
  match scope with
  | .established => result
  | _ => .undetermined

/-! ## 保护范围与建设控制地带 -/

/-- 特殊需要、安全保障、先行同意和政府批准分别取证。两组程序按地方和全国重点分别记录。 -/
@[legal_model] structure Works where
  specialNeed : FactStatus
  safe : FactStatus
  superiorConsentBefore : FactStatus
  designatingGovApproval : FactStatus
  centralConsentBefore : FactStatus
  provincialGovApproval : FactStatus

@[legal_model] def protectedArea : LegalModel (FactStatus → Works → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_004", "2024-11-08"⟩ 28 "2"
        "因特殊情况需要在省级或者设区的市级、县级文物保护单位的保护范围内进行前款规定的建设工程或者作业的，必须经核定公布该文物保护单位的人民政府批准，在批准前应当征得上一级人民政府文物行政部门同意；在全国重点文物保护单位的保护范围内进行前款规定的建设工程或者作业的，必须经省、自治区、直辖市人民政府批准，在批准前应当征得国务院文物行政部门同意。"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_04_004", "2024-11-08"⟩ 28 "1"
        "在文物保护单位的保护范围内不得进行文物保护工程以外的其他建设工程或者爆破、钻探、挖掘等作业；因特殊情况需要进行的，必须保证文物保护单位的安全。", .relatedProvision, "禁止范围与特殊需要下的安全要求。"⟩]
     conclusion := "全国重点须先获国务院文物行政部门同意再经省级政府批准。地方各级须先获上一级政府文物行政部门同意再经核定公布的政府批准。"
     scopeNote := "仅核保护范围内第一款所指工程或作业。全国重点属性否定指已确认地方级别。"
     externalFacts := ["级别、特殊需要、安全保障、对应同意在批准之前及批准事实。"] },
   fun national w =>
     let procedure := match national with
       | .established => w.centralConsentBefore.and w.provincialGovApproval
       | .negated => w.superiorConsentBefore.and w.designatingGovApproval
       | .undetermined => .undetermined
     FactStatus.all [w.specialNeed, w.safe, procedure]⟩

theorem protected_requirements (w : Works) :
    (protectedArea.expected .established w = .established ↔
      w.specialNeed = .established ∧ w.safe = .established ∧
      w.centralConsentBefore = .established ∧ w.provincialGovApproval = .established) ∧
    (protectedArea.expected .negated w = .established ↔
      w.specialNeed = .established ∧ w.safe = .established ∧
      w.superiorConsentBefore = .established ∧ w.designatingGovApproval = .established) := by
  simp [protectedArea, FactStatus.all, FactStatus.and_eq_established_iff]

/-- 两个核对维度指同一同意机关是否符合国家规定。顺序按实际事件核定。 -/
@[legal_model] def controlZone :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_004", "2024-11-08"⟩ 29 "2"
        "在文物保护单位的建设控制地带内进行建设工程，不得破坏文物保护单位的历史风貌；工程设计方案应当根据文物保护单位的级别和建设工程对文物保护单位历史风貌的影响程度，经国家规定的文物行政部门同意后，依法取得建设工程规划许可。"
     methods := [.literal]
     conclusion := "不破坏历史风貌，按级别和影响程度确定的文物行政部门先同意，再依法取得规划许可。"
     scopeNote := "仅核建设控制地带内建设工程。具体权限依国家规定外查，不由级别单独推算。"
     externalFacts := ["历史风貌保持、同意机关对级别与影响程度的适配、同意在先、依法取得规划许可。"] },
   fun preserved gradeMatch impactMatch consentBefore permit =>
     FactStatus.all [preserved, gradeMatch, impactMatch, consentBefore, permit]⟩

theorem control_zone_iff (p g i c l : FactStatus) :
    controlZone.expected p g i c l = .established ↔
      p = .established ∧ g = .established ∧ i = .established ∧
      c = .established ∧ l = .established := by
  simp [controlZone, FactStatus.all, FactStatus.and_eq_established_iff]

example : controlZone.expected .established .established .undetermined .established .established =
    .undetermined := by decide

/-! ## 选址与移拆 -/

/-- 以同一不可移动文物的核定状态区分。未定级有明确事实基础，级别缺证另用 none。 -/
@[legal_model, legal_non_action] inductive Grade where
  | provincial | city | county | national | ungraded
  deriving DecidableEq

@[legal_model] def localGrades : LegalModel (List Grade) :=
  ⟨{ source := .inEdition ⟨"cn_04_004", "2024-11-08"⟩ 31 "3"
        "无法实施原址保护，省级或者设区的市级、县级文物保护单位需要迁移异地保护或者拆除的，应当报省、自治区、直辖市人民政府批准"
     methods := [.literal]
     conclusion := "这三类均由省级政府批准。"
     scopeNote := "省级另查前置同意。" }, [.provincial, .city, .county]⟩

@[legal_model] def localTerms : LegalModel.EnumerationMapping localGrades where
  entries := [("省级", [.provincial]), ("设区的市级", [.city]), ("县级", [.county])]

@[legal_model] def otherGrades : LegalModel (List Grade) :=
  ⟨{ source := .inEdition ⟨"cn_04_004", "2024-11-08"⟩ 31 "3"
        "全国重点文物保护单位不得拆除；需要迁移的，必须由省、自治区、直辖市人民政府报国务院批准。未定级不可移动文物需要迁移异地保护或者拆除的，应当报省、自治区、直辖市人民政府文物行政部门批准。"
     methods := [.literal]
     conclusion := "全国重点与未定级分别适用独立的移拆规则。"
     scopeNote := "与前三类的省级政府批准路径分开。" }, [.national, .ungraded]⟩

@[legal_model] def otherTerms : LegalModel.EnumerationMapping otherGrades where
  entries := [("全国重点文物保护单位", [.national]), ("未定级不可移动文物", [.ungraded])]

/-- 特殊情况不能避开时，核对原址优先义务和实际原址保护的开工手续。 -/
@[legal_model] def inPlace :
    LegalModel (Option Grade → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_004", "2024-11-08"⟩ 31 "1"
        "建设工程选址，应当尽可能避开不可移动文物；因特殊情况不能避开的，应当尽可能实施原址保护。"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_04_004", "2024-11-08"⟩ 31 "2"
        "实施原址保护的，建设单位应当事先确定原址保护措施，根据文物保护单位的级别报相应的文物行政部门批准；未定级不可移动文物的原址保护措施，报县级人民政府文物行政部门批准；未经批准的，不得开工建设。", .relatedProvision, "原址保护的开工条件。"⟩]
     conclusion := "尽可能避开后确因特殊情况不能避开，能原址保护就应实施。实施时先定措施，未定级报县级政府文物行政部门，定级按级别报相应文物行政部门。"
     scopeNote := "第一项仅核原址优先，第二项仅在实际原址保护时核开工前手续。已实施却认定无法实施时两项待核。"
     externalFacts := ["级别、原址可行性、实际选择、事先确定措施、县级及按级别相应的文物行政部门批准。"] },
   fun grade feasible chosen measures county corresponding =>
     let approval := match grade with
       | none => .undetermined
       | some .ungraded => county
       | some _ => corresponding
     match feasible, chosen with
     | .negated, .established => (.undetermined, .undetermined)
     | _, _ => (feasible.not.or chosen, scopedResult chosen (measures.and approval))⟩

theorem priority_and_permit (g : Option Grade) (m c a : FactStatus) :
    inPlace.expected g .established .negated m c a = (.negated, .undetermined) ∧
    inPlace.expected g .negated .established m c a = (.undetermined, .undetermined) ∧
    inPlace.expected none .established .established .established c a =
      (.established, .undetermined) ∧
    inPlace.expected (some .ungraded) .established .established m c a =
      (.established, m.and c) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- 在确需相应处置的假设下分别查询迁移和拆除。省级政府上报与自行批准分列。 -/
@[legal_model] structure Removal where
  provincialApproval : FactStatus
  priorCentralConsent : FactStatus
  provincialSubmission : FactStatus
  councilApproval : FactStatus
  provincialDepartmentApproval : FactStatus

@[legal_model] def removal : LegalModel (Option Grade → Removal → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_004", "2024-11-08"⟩ 31 "3"
        "无法实施原址保护，省级或者设区的市级、县级文物保护单位需要迁移异地保护或者拆除的，应当报省、自治区、直辖市人民政府批准；迁移或者拆除省级文物保护单位的，批准前必须征得国务院文物行政部门同意。全国重点文物保护单位不得拆除；需要迁移的，必须由省、自治区、直辖市人民政府报国务院批准。未定级不可移动文物需要迁移异地保护或者拆除的，应当报省、自治区、直辖市人民政府文物行政部门批准。"
     methods := [.literal, .systematic]
     supporting := [⟨inPlace.reading.source, .relatedProvision, "先核选址与原址优先。"⟩]
     conclusion := "全国重点迁移须省级政府报国务院批准，拆除禁止。省级须中央文物部门先同意，市县级与省级均由省级政府批准。未定级报省级政府文物行政部门批准。"
     scopeNote := "仅核移拆权限，不反推无法原址保护或移拆必要性。全国重点禁拆不因批准而解除。"
     externalFacts := ["级别、针对所查处置的同意顺序、上报和批准。"] },
   fun grade r =>
     match grade with
     | none => (.undetermined, .undetermined)
     | some .national => (r.provincialSubmission.and r.councilApproval, .negated)
     | some g =>
       let result := match g with
         | .provincial => r.priorCentralConsent.and r.provincialApproval
         | .ungraded => r.provincialDepartmentApproval
         | _ => r.provincialApproval
       (result, result)⟩

/-- 即使省级迁移报批齐全，仍可能未履行原址保护优先义务。 -/
theorem approval_without_priority (m c p s a d : FactStatus) :
    (inPlace.expected (some .provincial) .established .negated m c p).1 = .negated ∧
    (removal.expected (some .provincial) ⟨.established, .established, s, a, d⟩).1 =
      .established := by
  exact ⟨rfl, rfl⟩

theorem national_distinction (r : Removal) :
    ((removal.expected (some .national) r).1 = .established ↔
      r.provincialSubmission = .established ∧ r.councilApproval = .established) ∧
    (removal.expected (some .national) r).2 = .negated ∧
    removal.expected none r = (.undetermined, .undetermined) := by
  simp [removal, FactStatus.and_eq_established_iff]

theorem local_distinction (s a d : FactStatus) :
    let r : Removal := ⟨.established, .negated, s, a, d⟩
    removal.expected (some .provincial) r = (.negated, .negated) ∧
    removal.expected (some .city) r = (.established, .established) ∧
    removal.expected (some .county) r = (.established, .established) ∧
    removal.expected (some .ungraded) r = (d, d) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## 科研发掘和配合发掘 -/

/-- 意见针对社会科学研究机构、其他科研机构及有关专家，均须在相应批准或审核之前征求。 -/
@[legal_model] structure Research where
  planByExcavator : FactStatus
  consultedBefore : FactStatus
  departmentApproval : FactStatus
  reviewedThenSubmitted : FactStatus
  councilApproval : FactStatus

@[legal_model] def research : LegalModel (FactStatus → Research → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_004", "2024-11-08"⟩ 42 "1"
        "从事考古发掘的单位，为了科学研究进行考古发掘，应当提出发掘计划，报国务院文物行政部门批准；对全国重点文物保护单位的考古发掘计划，应当经国务院文物行政部门审核后报国务院批准。国务院文物行政部门在批准或者审核前，应当征求社会科学研究机构及其他科研机构和有关专家的意见。"
     methods := [.literal]
     conclusion := "单位提出科研发掘计划，国务院文物行政部门先征求意见。一般由该部门批准，全国重点须经该部门审核后报国务院批准。"
     scopeNote := "限发掘单位为科研开展的发掘。单位资质另核。"
     externalFacts := ["全国重点属性、提出计划、事前征求各方意见、部门批准、审核后上报及国务院批准。"] },
   fun national r =>
     let decision := match national with
       | .established => r.reviewedThenSubmitted.and r.councilApproval
       | .negated => r.departmentApproval
       | .undetermined => .undetermined
     FactStatus.all [r.planByExcavator, r.consultedBefore, decision]⟩

theorem research_routes (r : Research) :
    (research.expected .established r = .established ↔
      r.planByExcavator = .established ∧ r.consultedBefore = .established ∧
      r.reviewedThenSubmitted = .established ∧ r.councilApproval = .established) ∧
    (research.expected .negated r = .established ↔
      r.planByExcavator = .established ∧ r.consultedBefore = .established ∧
      r.departmentApproval = .established) := by
  simp [research, FactStatus.all, FactStatus.and_eq_established_iff]

/-- 第一款的勘探基础和省级部门提案，与第二款的省级部门组织和同步补办分别核实。 -/
@[legal_model] structure Excavation where
  provincialPlanBasedOnSurvey : FactStatus
  priorConsultation : FactStatus
  centralDepartmentApproval : FactStatus
  provincialOrganization : FactStatus
  concurrentFormalities : FactStatus

@[legal_model] def rescueTrigger :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_004", "2024-11-08"⟩ 44 "2"
        "确因建设工期紧迫或者有自然破坏危险，对古文化遗址、古墓葬急需进行抢救发掘的，由省、自治区、直辖市人民政府文物行政部门组织发掘，并同时补办审批手续。"
     methods := [.literal]
     conclusion := "工期紧迫或自然破坏危险须造成抢救发掘的急需，客体限古文化遗址或古墓葬。"
     scopeNote := "急需按与所述原因的联系核定。"
     externalFacts := ["工期紧迫、自然破坏危险、属于两类对象之一、因此急需抢救发掘。"] },
   fun deadline danger site urgent => ((deadline.or danger).and site).and urgent⟩

@[legal_model] def cooperating :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Excavation → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_004", "2024-11-08"⟩ 44 "1"
        "需要配合进行考古发掘工作的，省、自治区、直辖市人民政府文物行政部门应当在勘探工作的基础上提出发掘计划，报国务院文物行政部门批准。国务院文物行政部门在批准前，应当征求社会科学研究机构及其他科研机构和有关专家的意见。"
     methods := [.literal, .systematic]
     supporting := [⟨rescueTrigger.reading.source, .relatedProvision, "抢救发掘特别程序。"⟩]
     conclusion := "通常由省级政府文物行政部门以勘探为基础提计划，国务院文物行政部门先征求意见再批准。抢救时省级部门组织并同时补办。"
     scopeNote := "配合发掘启动环节。补办不代表已获批准。"
     externalFacts := ["抢救条件、勘探与提案、事前征求各方意见及批准、组织及同步补办。"] },
   fun deadline danger site urgent e =>
     match rescueTrigger.expected deadline danger site urgent with
     | .established => e.provincialOrganization.and e.concurrentFormalities
     | .negated => FactStatus.all [e.provincialPlanBasedOnSurvey, e.priorConsultation,
         e.centralDepartmentApproval]
     | .undetermined => .undetermined⟩

theorem rescue_conditions (d n s u : FactStatus) :
    rescueTrigger.expected d n s u = .established ↔
      (d = .established ∨ n = .established) ∧ s = .established ∧ u = .established := by
  cases d <;> cases n <;> simp [rescueTrigger, FactStatus.or,
    FactStatus.and_eq_established_iff]

theorem rescue_procedure (e : Excavation) :
    (cooperating.expected .negated .established .established .established e = .established ↔
      e.provincialOrganization = .established ∧ e.concurrentFormalities = .established) ∧
    (cooperating.expected .established .negated .established .negated e = .established ↔
      e.provincialPlanBasedOnSurvey = .established ∧ e.priorConsultation = .established ∧
      e.centralDepartmentApproval = .established) ∧
    cooperating.expected .established .negated .undetermined .established e = .undetermined := by
  change (e.provincialOrganization.and e.concurrentFormalities = .established ↔ _) ∧
    (FactStatus.all [e.provincialPlanBasedOnSurvey, e.priorConsultation,
      e.centralDepartmentApproval] = .established ↔ _) ∧ FactStatus.undetermined = .undetermined
  simp [FactStatus.all, FactStatus.and_eq_established_iff]

/-! ## 国有馆藏的调拨与借用 -/

/-- 对国有馆藏分别查国务院文物行政部门权限、省级政府文物行政部门权限、
省级调拨一级文物的中央备案义务。 -/
@[legal_model] def allocation :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_004", "2024-11-08"⟩ 54 "1"
        "国务院文物行政部门可以调拨全国的国有馆藏文物。省、自治区、直辖市人民政府文物行政部门可以调拨本行政区域内其主管的国有文物收藏单位馆藏文物；调拨国有馆藏一级文物，应当报国务院文物行政部门备案。"
     methods := [.literal]
     conclusion := "中央有全国权限，省级须同时在辖区内且由其主管。单查省级调拨时一级文物报中央备案。"
     scopeNote := "限定国有馆藏。备案义务不反推调拨权限，也不据此评价越权调拨的后果。"
     externalFacts := ["单位在本行政区域、受该省级部门主管、文物属一级。"] },
   fun localUnit supervised first =>
     let power := localUnit.and supervised
     (.established, power, scopedResult power first)⟩

theorem territorial_limit (l s f : FactStatus) :
    ((allocation.expected l s f).2.1 = .established ↔
      l = .established ∧ s = .established) ∧
    ((allocation.expected l s f).2.2 = .established ↔
      l = .established ∧ s = .established ∧ f = .established) ∧
    (allocation.expected l s f).1 = .established := by
  cases l <;> cases s <;> cases f <;> decide

/-- 国有单位之间借用。中央备案指与主管部门备案同时办理。 -/
@[legal_model] def filings : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_004", "2024-11-08"⟩ 56 "1"
        "国有文物收藏单位之间因举办展览、科学研究等需借用馆藏文物的，应当报主管的文物行政部门备案；借用馆藏一级文物的，应当同时报国务院文物行政部门备案。"
     methods := [.literal]
     conclusion := "主管文物行政部门备案必需，一级另须同时报国务院文物行政部门备案。"
     scopeNote := "限国有文物收藏单位之间因举办展览、科学研究等需要借用的情形。"
     externalFacts := ["一级属性、主管备案、同步中央备案。"] },
   fun first regular simultaneous => regular.and (first.not.or simultaneous)⟩

theorem simultaneous_filing (f r c : FactStatus) :
    filings.expected f r c = .established ↔
      r = .established ∧ (f = .negated ∨ c = .established) := by
  cases f <;> cases r <;> cases c <;> decide

/-- 非国有收藏单位及其他单位办展时核指定批准机关。 -/
@[legal_model] def exhibition : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_004", "2024-11-08"⟩ 56 "2"
        "非国有文物收藏单位和其他单位举办展览需借用国有馆藏文物的，应当报主管的文物行政部门批准；借用国有馆藏一级文物的，应当经国务院文物行政部门批准。"
     methods := [.literal, .systematic]
     supporting := [⟨filings.reading.source, .relatedProvision, "第一款明示同时备案，第二款单列一级批准机关。"⟩]
     conclusion := "一级查国务院文物行政部门批准，非一级查主管文物行政部门批准。"
     scopeNote := "限本款主体办展借用国有馆藏。仅查对应批准，不断言排除其他手续。"
     externalFacts := ["一级属性、主管批准、中央批准。"] },
   fun first regular central => match first with
     | .established => central
     | .negated => regular
     | .undetermined => .undetermined⟩

theorem exhibition_authority (r c : FactStatus) :
    exhibition.expected .established r c = c ∧ exhibition.expected .negated r c = r ∧
    exhibition.expected .undetermined r c = .undetermined := by
  exact ⟨rfl, rfl, rfl⟩

/-- 以完整周年数和是否尚有余期精确表示约定期间。缺失期间不等于零。 -/
@[legal_model] def agreement :
    LegalModel (FactStatus → FactStatus → Option Nat → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_004", "2024-11-08"⟩ 56 "3"
        "文物收藏单位之间借用文物的，应当签订借用协议，协议约定的期限不得超过三年。"
     methods := [.literal]
     conclusion := "文物收藏单位之间须签约。“不得超过”允许整三年，满三年另有余期即超限。"
     scopeNote := "仅查签约及约定上限。单位性质不明或非双方均为收藏单位时不作判断。"
     assumptions := ["按约定期间的完整周年计，不把年固定折成日。余期指不足下一整年的正期间。"]
     externalFacts := ["双方是否均为文物收藏单位、协议签订、约定完整周年数与余期。"] },
   fun between signed years extra =>
     let withinLimit := match years with
       | none => .undetermined
       | some n => if n < 3 then .established else if n = 3 then extra.not else .negated
     scopedResult between (signed.and withinLimit)⟩

theorem term_limit (n : Nat) (s e : FactStatus) :
    agreement.expected .established s (some n) e = .established ↔
      s = .established ∧ (n < 3 ∨ (n = 3 ∧ e = .negated)) := by
  simp only [agreement, scopedResult, FactStatus.and_eq_established_iff]
  by_cases h : n < 3
  · simp [h]
  · by_cases he : n = 3 <;> cases e <;> simp [h, he, FactStatus.not]

theorem anniversary_edges (e : FactStatus) :
    let check := agreement.expected .established .established
    check (some 0) e = .established ∧ check (some 1) e = .established ∧
    check (some 2) e = .established ∧ check (some 3) e = e.not ∧
    check (some 4) e = .negated ∧ check none e = .undetermined := by
  cases e <;> decide

theorem agreement_scope (s e : FactStatus) (n : Option Nat) :
    agreement.expected .negated s n e = .undetermined ∧
    agreement.expected .undetermined s n e = .undetermined ∧
    agreement.expected .established s none e = s.and .undetermined := by
  exact ⟨rfl, rfl, rfl⟩

example : agreement.expected .established .established (some 3) .established = .negated := by decide

/-! ## 民间收藏 -/

/-- 取得文物的来源类别，记录权源而非向持有人发出行为指令。 -/
@[legal_model, legal_non_action] inductive Provenance where
  | estate | gift | dealer | auction | personalExchange | personalTransfer | other
  deriving DecidableEq

@[legal_model] def successionSources : LegalModel (List Provenance) :=
  ⟨{ source := .inEdition ⟨"cn_04_004", "2024-11-08"⟩ 67 "1.1"
        "（一）依法继承或者接受赠与；"
     methods := [.literal]
     conclusion := "继承与受赠各自足以构成一类来源。"
     scopeNote := "第67条第1款第1项的来源分类。" }, [.estate, .gift]⟩

@[legal_model] def successionSourcesTerms : LegalModel.EnumerationMapping successionSources where
  entries := [("依法继承", [.estate]), ("接受赠与", [.gift])]

@[legal_model] def dealerSource : LegalModel (List Provenance) :=
  ⟨{ source := .inEdition ⟨"cn_04_004", "2024-11-08"⟩ 67 "1.2"
        "（二）从文物销售单位购买；"
     methods := [.literal]
     conclusion := "须核销售方为文物销售单位。"
     scopeNote := "第67条第1款第2项的来源分类。" }, [.dealer]⟩

@[legal_model] def dealerSourceTerms : LegalModel.EnumerationMapping dealerSource where
  entries := [("从文物销售单位购买", [.dealer])]

@[legal_model] def auctionSource : LegalModel (List Provenance) :=
  ⟨{ source := .inEdition ⟨"cn_04_004", "2024-11-08"⟩ 67 "1.3"
        "（三）通过经营文物拍卖的拍卖企业（以下称文物拍卖企业）购买；"
     methods := [.literal]
     conclusion := "须核拍卖企业经营文物拍卖。"
     scopeNote := "第67条第1款第3项的来源分类。" }, [.auction]⟩

@[legal_model] def auctionSourceTerms : LegalModel.EnumerationMapping auctionSource where
  entries := [("通过经营文物拍卖的拍卖企业（以下称文物拍卖企业）购买", [.auction])]

@[legal_model] def personalSources : LegalModel (List Provenance) :=
  ⟨{ source := .inEdition ⟨"cn_04_004", "2024-11-08"⟩ 67 "1.4"
        "（四）公民个人合法所有的文物相互交换或者依法转让；"
     methods := [.literal]
     conclusion := "交换和依法转让均须核对公民个人合法所有。"
     scopeNote := "第67条第1款第4项的来源分类。" }, [.personalExchange, .personalTransfer]⟩

@[legal_model] def personalSourcesTerms : LegalModel.EnumerationMapping personalSources where
  entries := [("相互交换", [.personalExchange]), ("依法转让", [.personalTransfer])]

@[legal_model] def otherSource : LegalModel (List Provenance) :=
  ⟨{ source := .inEdition ⟨"cn_04_004", "2024-11-08"⟩ 67 "1.5"
        "（五）国家规定的其他合法方式。"
     methods := [.literal]
     conclusion := "其余来源须有国家规定且合法。"
     scopeNote := "第67条第1款第5项的来源分类。" }, [.other]⟩

@[legal_model] def otherSourceTerms : LegalModel.EnumerationMapping otherSource where
  entries := [("国家规定的其他合法方式", [.other])]

/-- 单件文物的来源证据。第四项共用所有权条件，第五项分查国家规定与合法性。 -/
@[legal_model] structure Evidence where
  lawfulInheritance : FactStatus
  acceptedGift : FactStatus
  dealerPurchase : FactStatus
  auctionPurchase : FactStatus
  lawfulPersonalOwnership : FactStatus
  mutualExchange : FactStatus
  lawfulTransfer : FactStatus
  prescribed : FactStatus
  lawfulOther : FactStatus

@[legal_model] def privateCollection : LegalModel (FactStatus → Evidence → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_004", "2024-11-08"⟩ 67 "1"
        "文物收藏单位以外的公民、组织可以收藏通过下列方式取得的文物："
     methods := [.literal]
     supporting := [⟨successionSources.reading.source, .relatedProvision, "继承与受赠各自足以构成一类来源。"⟩,
       ⟨dealerSource.reading.source, .relatedProvision, "须核销售方为文物销售单位。"⟩,
       ⟨auctionSource.reading.source, .relatedProvision, "须核拍卖企业经营文物拍卖。"⟩,
       ⟨personalSources.reading.source, .relatedProvision, "交换和依法转让均须核对公民个人合法所有。"⟩,
       ⟨otherSource.reading.source, .relatedProvision, "其余来源须有国家规定且合法。"⟩]
     conclusion := "限文物收藏单位以外的公民、组织。任一法定来源成立即满足本款来源要求。"
     scopeNote := "不判断具体交易效力或能否买卖。未查清的替代来源保留待核。"
     externalFacts := ["主体资格、继承与受赠、购买渠道、个人所有权、交换或转让、其他方式的规范依据与合法性。"] },
   fun outside e =>
     let sources := successionSources.expected ++ dealerSource.expected ++ auctionSource.expected ++
       personalSources.expected ++ otherSource.expected
     let evidence : Provenance → FactStatus
       | .estate => e.lawfulInheritance
       | .gift => e.acceptedGift
       | .dealer => e.dealerPurchase
       | .auction => e.auctionPurchase
       | .personalExchange => e.lawfulPersonalOwnership.and e.mutualExchange
       | .personalTransfer => e.lawfulPersonalOwnership.and e.lawfulTransfer
       | .other => e.prescribed.and e.lawfulOther
     scopedResult outside (sources.foldr (fun p rest => (evidence p).or rest) .negated)⟩

theorem provenance_iff (e : Evidence) :
    privateCollection.expected .established e = .established ↔
      e.lawfulInheritance = .established ∨ e.acceptedGift = .established ∨
      e.dealerPurchase = .established ∨ e.auctionPurchase = .established ∨
      (e.lawfulPersonalOwnership = .established ∧ e.mutualExchange = .established) ∨
      (e.lawfulPersonalOwnership = .established ∧ e.lawfulTransfer = .established) ∨
      (e.prescribed = .established ∧ e.lawfulOther = .established) := by
  have disj (a b : FactStatus) : a.or b = .established ↔
      a = .established ∨ b = .established := by cases a <;> cases b <;> decide
  simp [privateCollection, scopedResult, successionSources, dealerSource, auctionSource,
    personalSources, otherSource, disj, FactStatus.and_eq_established_iff]

theorem personal_title (o x t : FactStatus) :
    privateCollection.expected .established
      ⟨.negated, .negated, .negated, .negated, o, x, t, .negated, .negated⟩ = .established ↔
      o = .established ∧ (x = .established ∨ t = .established) := by
  cases o <;> cases x <;> cases t <;> decide

theorem other_basis (p l : FactStatus) :
    privateCollection.expected .established
      ⟨.negated, .negated, .negated, .negated, .negated, .negated, .negated, p, l⟩ = p.and l := by
  cases p <;> cases l <;> decide

theorem collector_scope (e : Evidence) :
    privateCollection.expected .negated e = .undetermined ∧
    privateCollection.expected .undetermined e = .undetermined := by
  exact ⟨rfl, rfl⟩

-- 以核对过的条款项序列检查错引，也检查内联的补充依据。
example :
    let positions := fun (r : Interpretation.Reading LawSource.SourceText) =>
      (r.source :: r.supporting.map (·.source)).map fun s =>
        (s.provision.article, s.provision.paragraph)
    [protectedArea.reading, controlZone.reading, localGrades.reading, otherGrades.reading,
      inPlace.reading, removal.reading, research.reading, rescueTrigger.reading,
      cooperating.reading, allocation.reading, filings.reading, exhibition.reading,
      agreement.reading, privateCollection.reading].map positions =
    [[(28, "2"), (28, "1")], [(29, "2")], [(31, "3")], [(31, "3")],
      [(31, "1"), (31, "2")], [(31, "3"), (31, "1")], [(42, "1")], [(44, "2")],
      [(44, "1"), (44, "2")], [(54, "1")], [(56, "1")], [(56, "2"), (56, "1")],
      [(56, "3")], [(67, "1"), (67, "1.1"), (67, "1.2"), (67, "1.3"), (67, "1.4"),
        (67, "1.5")]] := by rfl

/-! ## 逐条原文—规则机器核验投影（第 28、29、31、42、44、54、56、67 条） -/

/-- 本模块《文物保护法》工程、发掘、调拨借用与民间收藏各规范分句类别。 -/
@[legal_model, legal_non_action] inductive RelicProtectionNormClause where
  | art28p1NoWorksInProtectedArea
  | art28p1EnsureSafetyForSpecialWorks
  | art28p2LocalProtectedAreaApproval
  | art28p2NationalProtectedAreaApproval
  | art29p1DesignateControlZone
  | art29p2NoHistoricAppearanceHarm
  | art29p2ControlZoneDesignConsentAndPermit
  | art31p1AvoidImmovableRelics
  | art31p1InPlaceProtectionPriority
  | art31p2InPlaceMeasuresApproval
  | art31p2NoUnapprovedConstruction
  | art31p3LocalRelocationOrDemolition
  | art31p3NationalNoDemolition
  | art31p3NationalRelocationStateCouncil
  | art31p3UngradedRelocationOrDemolition
  | art31p4StateRelicDemolitionSupervision
  | art31p5BudgetInclusionDuty
  | art42ResearchExcavationApproval
  | art42PriorExpertConsultation
  | art44p1CooperatingExcavationApproval
  | art44p1PriorExpertConsultation
  | art44p2UrgentRescueExcavation
  | art54p1StateCouncilAllocation
  | art54p1ProvincialAllocation
  | art54p1FirstGradeAllocationFiling
  | art54p2StateCollectionApplyAllocation
  | art56p1StateBorrowFiling
  | art56p1FirstGradeBorrowCentralFiling
  | art56p2NonStateExhibitionApproval
  | art56p2FirstGradeExhibitionCentralApproval
  | art56p3BorrowAgreementThreeYearCap
  | art67p1PrivateCollectionIntro
  | art67p2PrivateCollectionCirculation
  deriving DecidableEq, Repr

@[legal_model] def art28p1BanClause : LegalModel (List RelicProtectionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_004", "2024-11-08"⟩ (.ordinary 28) "1"
    "在文物保护单位的保护范围内不得进行文物保护工程以外的其他建设工程或者爆破、钻探、挖掘等作业；").literalModel
    "在文物保护单位保护范围内不得进行文物保护工程以外的建设工程或爆破钻探挖掘等作业。"
    "仅核对第 28 条第 1 款前句的保护范围工程作业禁令。"
    [.art28p1NoWorksInProtectedArea]

@[legal_model] def art28p1BanMapping : LegalModel.EnumerationMapping art28p1BanClause :=
  art28p1BanClause.mapSingleExplicit "在文物保护单位的保护范围内不得进行文物保护工程以外的其他建设工程或者爆破、钻探、挖掘等作业" [.art28p1NoWorksInProtectedArea]

@[norm_projection] def art28p1BanProjection : LegalModel.EnumerationProjection art28p1BanClause :=
  art28p1BanMapping.statement .prohibition "任何单位或个人"
    (decode := art28p1BanMapping.decodeExact
      "在文物保护单位的保护范围内进行文物保护工程以外的其他建设工程或者爆破、钻探、挖掘等作业"
      "在文物保护单位的保护范围内不得进行文物保护工程以外的其他建设工程或者爆破、钻探、挖掘等作业")
    (prerequisites := ["在文物保护单位的保护范围内"])
    (exceptions := ["因特殊情况需要进行的，必须保证文物保护单位的安全"])

@[legal_model] def art28p1SafetyClause : LegalModel (List RelicProtectionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_004", "2024-11-08"⟩ (.ordinary 28) "1"
    "因特殊情况需要进行的，必须保证文物保护单位的安全。").literalModel
    "因特殊情况需要在保护范围内进行建设工程或者作业的，必须保证文物保护单位的安全。"
    "仅核对第 28 条第 1 款后句的安全保障义务。"
    [.art28p1EnsureSafetyForSpecialWorks]

@[legal_model] def art28p1SafetyMapping : LegalModel.EnumerationMapping art28p1SafetyClause :=
  art28p1SafetyClause.mapSingleExplicit "因特殊情况需要进行的，必须保证文物保护单位的安全" [.art28p1EnsureSafetyForSpecialWorks]

@[norm_projection] def art28p1SafetyProjection : LegalModel.EnumerationProjection art28p1SafetyClause :=
  art28p1SafetyMapping.statement .duty "进行特殊作业的单位"
    (decode := art28p1SafetyMapping.decodeExact
      "保证文物保护单位的安全"
      "因特殊情况需要进行的，必须保证文物保护单位的安全")
    (prerequisites := ["因特殊情况需要在保护范围内进行建设工程或者作业"])

@[legal_model] def art28p2LocalClause : LegalModel (List RelicProtectionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_004", "2024-11-08"⟩ (.ordinary 28) "2"
    "因特殊情况需要在省级或者设区的市级、县级文物保护单位的保护范围内进行前款规定的建设工程或者作业的，必须经核定公布该文物保护单位的人民政府批准，在批准前应当征得上一级人民政府文物行政部门同意；").literalModel
    "地方各级文物保护单位保护范围内进行特殊建设工程或作业，须经核定公布的人民政府批准并事前征得上一级文物行政部门同意。"
    "仅核对第 28 条第 2 款前句的地方保护单位审批程序。"
    [.art28p2LocalProtectedAreaApproval]

@[legal_model] def art28p2LocalMapping : LegalModel.EnumerationMapping art28p2LocalClause :=
  art28p2LocalClause.mapSingleExplicit
    "因特殊情况需要在省级或者设区的市级、县级文物保护单位的保护范围内进行前款规定的建设工程或者作业的，必须经核定公布该文物保护单位的人民政府批准，在批准前应当征得上一级人民政府文物行政部门同意"
    [.art28p2LocalProtectedAreaApproval]

@[norm_projection] def art28p2LocalProjection : LegalModel.EnumerationProjection art28p2LocalClause :=
  art28p2LocalMapping.statement .procedure "核定公布该文物保护单位的人民政府"
    (decode := art28p2LocalMapping.decodeExact
      "批准在省级或者设区的市级、县级文物保护单位的保护范围内进行建设工程或者作业，批准前应当征得上一级人民政府文物行政部门同意"
      "因特殊情况需要在省级或者设区的市级、县级文物保护单位的保护范围内进行前款规定的建设工程或者作业的，必须经核定公布该文物保护单位的人民政府批准，在批准前应当征得上一级人民政府文物行政部门同意")
    (prerequisites := ["因特殊情况需要在省级或者设区的市级、县级文物保护单位的保护范围内进行建设工程或者作业"])

@[legal_model] def art28p2NationalClause : LegalModel (List RelicProtectionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_004", "2024-11-08"⟩ (.ordinary 28) "2"
    "在全国重点文物保护单位的保护范围内进行前款规定的建设工程或者作业的，必须经省、自治区、直辖市人民政府批准，在批准前应当征得国务院文物行政部门同意。").literalModel
    "全国重点文物保护单位保护范围内进行特殊建设工程或作业，须经省级政府批准并事前征得国务院文物行政部门同意。"
    "仅核对第 28 条第 2 款后句的全国重点保护单位审批程序。"
    [.art28p2NationalProtectedAreaApproval]

@[legal_model] def art28p2NationalMapping : LegalModel.EnumerationMapping art28p2NationalClause :=
  art28p2NationalClause.mapSingleExplicit
    "在全国重点文物保护单位的保护范围内进行前款规定的建设工程或者作业的，必须经省、自治区、直辖市人民政府批准，在批准前应当征得国务院文物行政部门同意"
    [.art28p2NationalProtectedAreaApproval]

@[norm_projection] def art28p2NationalProjection : LegalModel.EnumerationProjection art28p2NationalClause :=
  art28p2NationalMapping.statement .procedure "省、自治区、直辖市人民政府"
    (decode := art28p2NationalMapping.decodeExact
      "批准在全国重点文物保护单位的保护范围内进行建设工程或者作业，批准前应当征得国务院文物行政部门同意"
      "在全国重点文物保护单位的保护范围内进行前款规定的建设工程或者作业的，必须经省、自治区、直辖市人民政府批准，在批准前应当征得国务院文物行政部门同意")
    (prerequisites := ["在全国重点文物保护单位的保护范围内进行建设工程或者作业"])

@[legal_source] def art29p1Source : LawSource.SourceText :=
  .inEdition ⟨"cn_04_004", "2024-11-08"⟩ (.ordinary 29) "1"
    "根据保护文物的实际需要，经省、自治区、直辖市人民政府批准，可以在文物保护单位的周围划出一定的建设控制地带，并予以公布。"

@[legal_model] def art29p1Clause : LegalModel (List RelicProtectionNormClause) :=
  art29p1Source.literalModel
    "经省级政府批准，可以在文物保护单位周围划出建设控制地带并予以公布。"
    "仅核对第 29 条第 1 款的建设控制地带划定审批职权。"
    [.art29p1DesignateControlZone]

@[legal_model] def art29p1Mapping : LegalModel.EnumerationMapping art29p1Clause :=
  art29p1Clause.mapSingleExplicit "根据保护文物的实际需要，经省、自治区、直辖市人民政府批准，可以在文物保护单位的周围划出一定的建设控制地带，并予以公布"
  [.art29p1DesignateControlZone]

@[norm_projection] def art29p1Projection : LegalModel.EnumerationProjection art29p1Clause :=
  art29p1Mapping.statement .authority "省、自治区、直辖市人民政府"
    (decode := art29p1Mapping.decodeExact
      "批准在文物保护单位的周围划出一定的建设控制地带，并予以公布"
      "根据保护文物的实际需要，经省、自治区、直辖市人民政府批准，可以在文物保护单位的周围划出一定的建设控制地带，并予以公布")
    (prerequisites := ["根据保护文物的实际需要"])

@[legal_model] def art29p2BanClause : LegalModel (List RelicProtectionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_004", "2024-11-08"⟩ (.ordinary 29) "2"
    "在文物保护单位的建设控制地带内进行建设工程，不得破坏文物保护单位的历史风貌；").literalModel
    "在建设控制地带内进行建设工程不得破坏文物保护单位的历史风貌。"
    "仅核对第 29 条第 2 款前句的历史风貌保护禁令。"
    [.art29p2NoHistoricAppearanceHarm]

@[legal_model] def art29p2BanMapping : LegalModel.EnumerationMapping art29p2BanClause :=
  art29p2BanClause.mapSingleExplicit "在文物保护单位的建设控制地带内进行建设工程，不得破坏文物保护单位的历史风貌" [.art29p2NoHistoricAppearanceHarm]

@[norm_projection] def art29p2BanProjection : LegalModel.EnumerationProjection art29p2BanClause :=
  art29p2BanMapping.statement .prohibition "建设单位"
    (decode := art29p2BanMapping.decodeExact
      "在文物保护单位的建设控制地带内进行建设工程破坏文物保护单位的历史风貌"
      "在文物保护单位的建设控制地带内进行建设工程，不得破坏文物保护单位的历史风貌")
    (prerequisites := ["在文物保护单位的建设控制地带内进行建设工程"])

@[legal_model] def art29p2PermitClause : LegalModel (List RelicProtectionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_004", "2024-11-08"⟩ (.ordinary 29) "2"
    "工程设计方案应当根据文物保护单位的级别和建设工程对文物保护单位历史风貌的影响程度，经国家规定的文物行政部门同意后，依法取得建设工程规划许可。").literalModel
    "工程设计方案须按级别和影响程度经国家规定的文物行政部门同意后依法取得规划许可。"
    "仅核对第 29 条第 2 款后句的设计方案同意与规划许可程序。"
    [.art29p2ControlZoneDesignConsentAndPermit]

@[legal_model] def art29p2PermitMapping : LegalModel.EnumerationMapping art29p2PermitClause :=
  art29p2PermitClause.mapSingleExplicit
    "工程设计方案应当根据文物保护单位的级别和建设工程对文物保护单位历史风貌的影响程度，经国家规定的文物行政部门同意后，依法取得建设工程规划许可"
    [.art29p2ControlZoneDesignConsentAndPermit]

@[norm_projection] def art29p2PermitProjection : LegalModel.EnumerationProjection art29p2PermitClause :=
  art29p2PermitMapping.statement .procedure "建设单位"
    (decode := art29p2PermitMapping.decodeExact
      "工程设计方案应当根据文物保护单位的级别和建设工程对文物保护单位历史风貌的影响程度，经国家规定的文物行政部门同意后，依法取得建设工程规划许可"
      "工程设计方案应当根据文物保护单位的级别和建设工程对文物保护单位历史风貌的影响程度，经国家规定的文物行政部门同意后，依法取得建设工程规划许可")
    (prerequisites := ["在文物保护单位的建设控制地带内进行建设工程"])

@[legal_model] def art31p1AvoidClause : LegalModel (List RelicProtectionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_004", "2024-11-08"⟩ (.ordinary 31) "1"
    "建设工程选址，应当尽可能避开不可移动文物；").literalModel
    "建设工程选址应当尽可能避开不可移动文物。"
    "仅核对第 31 条第 1 款前句的选址避让义务。"
    [.art31p1AvoidImmovableRelics]

@[legal_model] def art31p1AvoidMapping : LegalModel.EnumerationMapping art31p1AvoidClause :=
  art31p1AvoidClause.mapSingleExplicit "建设工程选址，应当尽可能避开不可移动文物" [.art31p1AvoidImmovableRelics]

@[norm_projection] def art31p1AvoidProjection : LegalModel.EnumerationProjection art31p1AvoidClause :=
  art31p1AvoidMapping.statement .duty "建设单位"
    (decode := art31p1AvoidMapping.decodeExact
      "建设工程选址应当尽可能避开不可移动文物"
      "建设工程选址，应当尽可能避开不可移动文物")
    (prerequisites := ["建设工程选址"])

@[legal_model] def art31p1InPlaceClause : LegalModel (List RelicProtectionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_004", "2024-11-08"⟩ (.ordinary 31) "1"
    "因特殊情况不能避开的，应当尽可能实施原址保护。").literalModel
    "因特殊情况不能避开不可移动文物的，应当尽可能实施原址保护。"
    "仅核对第 31 条第 1 款后句的原址保护优先义务。"
    [.art31p1InPlaceProtectionPriority]

@[legal_model] def art31p1InPlaceMapping : LegalModel.EnumerationMapping art31p1InPlaceClause :=
  art31p1InPlaceClause.mapSingleExplicit "因特殊情况不能避开的，应当尽可能实施原址保护" [.art31p1InPlaceProtectionPriority]

@[norm_projection] def art31p1InPlaceProjection : LegalModel.EnumerationProjection art31p1InPlaceClause :=
  art31p1InPlaceMapping.statement .duty "建设单位"
    (decode := art31p1InPlaceMapping.decodeExact
      "因特殊情况不能避开的，应当尽可能实施原址保护"
      "因特殊情况不能避开的，应当尽可能实施原址保护")
    (prerequisites := ["因特殊情况不能避开不可移动文物"])

@[legal_model] def art31p2ApprovalClause : LegalModel (List RelicProtectionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_004", "2024-11-08"⟩ (.ordinary 31) "2"
    "实施原址保护的，建设单位应当事先确定原址保护措施，根据文物保护单位的级别报相应的文物行政部门批准；未定级不可移动文物的原址保护措施，报县级人民政府文物行政部门批准；").literalModel
    "实施原址保护须事先确定措施并分级报相应或县级文物行政部门批准。"
    "仅核对第 31 条第 2 款前段的原址保护措施审批程序。"
    [.art31p2InPlaceMeasuresApproval]

@[legal_model] def art31p2ApprovalMapping : LegalModel.EnumerationMapping art31p2ApprovalClause :=
  art31p2ApprovalClause.mapSingleExplicit
    "实施原址保护的，建设单位应当事先确定原址保护措施，根据文物保护单位的级别报相应的文物行政部门批准；未定级不可移动文物的原址保护措施，报县级人民政府文物行政部门批准"
    [.art31p2InPlaceMeasuresApproval]

@[norm_projection] def art31p2ApprovalProjection : LegalModel.EnumerationProjection art31p2ApprovalClause :=
  art31p2ApprovalMapping.statement .procedure "建设单位"
    (decode := art31p2ApprovalMapping.decodeExact
      "实施原址保护的，事先确定原址保护措施，根据文物保护单位的级别报相应的文物行政部门批准；未定级不可移动文物的原址保护措施，报县级人民政府文物行政部门批准"
      "实施原址保护的，建设单位应当事先确定原址保护措施，根据文物保护单位的级别报相应的文物行政部门批准；未定级不可移动文物的原址保护措施，报县级人民政府文物行政部门批准")
    (prerequisites := ["实施原址保护"])

@[legal_model] def art31p2BanClause : LegalModel (List RelicProtectionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_004", "2024-11-08"⟩ (.ordinary 31) "2"
    "未经批准的，不得开工建设。").literalModel
    "原址保护措施未经批准的，不得开工建设。"
    "仅核对第 31 条第 2 款后句的未经批准禁止开工规范。"
    [.art31p2NoUnapprovedConstruction]

@[legal_model] def art31p2BanMapping : LegalModel.EnumerationMapping art31p2BanClause :=
  art31p2BanClause.mapSingleExplicit "未经批准的，不得开工建设" [.art31p2NoUnapprovedConstruction]

@[norm_projection] def art31p2BanProjection : LegalModel.EnumerationProjection art31p2BanClause :=
  art31p2BanMapping.statement .prohibition "建设单位"
    (decode := art31p2BanMapping.decodeExact "未经批准开工建设" "未经批准的，不得开工建设")
    (prerequisites := ["原址保护措施未经批准"])

@[legal_model] def art31p3LocalClause : LegalModel (List RelicProtectionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_004", "2024-11-08"⟩ (.ordinary 31) "3"
    "无法实施原址保护，省级或者设区的市级、县级文物保护单位需要迁移异地保护或者拆除的，应当报省、自治区、直辖市人民政府批准；迁移或者拆除省级文物保护单位的，批准前必须征得国务院文物行政部门同意。").literalModel
    "地方各级文物保护单位无法原址保护而需迁移或拆除的，报省级政府批准，其中省级还须事前征得国务院文物行政部门同意。"
    "仅核对第 31 条第 3 款第一句的地方移拆审批程序。"
    [.art31p3LocalRelocationOrDemolition]

@[legal_model] def art31p3LocalMapping : LegalModel.EnumerationMapping art31p3LocalClause :=
  art31p3LocalClause.mapSingleExplicit
    "无法实施原址保护，省级或者设区的市级、县级文物保护单位需要迁移异地保护或者拆除的，应当报省、自治区、直辖市人民政府批准；迁移或者拆除省级文物保护单位的，批准前必须征得国务院文物行政部门同意"
    [.art31p3LocalRelocationOrDemolition]

@[norm_projection] def art31p3LocalProjection : LegalModel.EnumerationProjection art31p3LocalClause :=
  art31p3LocalMapping.statement .procedure "省、自治区、直辖市人民政府"
    (decode := art31p3LocalMapping.decodeExact
      "批准省级或者设区的市级、县级文物保护单位迁移异地保护或者拆除；迁移或者拆除省级文物保护单位的，批准前必须征得国务院文物行政部门同意"
      "无法实施原址保护，省级或者设区的市级、县级文物保护单位需要迁移异地保护或者拆除的，应当报省、自治区、直辖市人民政府批准；迁移或者拆除省级文物保护单位的，批准前必须征得国务院文物行政部门同意")
    (prerequisites := ["无法实施原址保护，省级或者设区的市级、县级文物保护单位需要迁移异地保护或者拆除"])

@[legal_model] def art31p3NatBanClause : LegalModel (List RelicProtectionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_004", "2024-11-08"⟩ (.ordinary 31) "3"
    "全国重点文物保护单位不得拆除；").literalModel
    "全国重点文物保护单位不得拆除。"
    "仅核对第 31 条第 3 款第二句前段的全国重点禁拆规范。"
    [.art31p3NationalNoDemolition]

@[legal_model] def art31p3NatBanMapping : LegalModel.EnumerationMapping art31p3NatBanClause :=
  art31p3NatBanClause.mapSingleExplicit "全国重点文物保护单位不得拆除" [.art31p3NationalNoDemolition]

@[norm_projection] def art31p3NatBanProjection : LegalModel.EnumerationProjection art31p3NatBanClause :=
  art31p3NatBanMapping.statement .prohibition "任何单位或个人"
    (decode := art31p3NatBanMapping.decodeExact "拆除全国重点文物保护单位" "全国重点文物保护单位不得拆除")
    (prerequisites := ["全国重点文物保护单位"])

@[legal_model] def art31p3NatMoveClause : LegalModel (List RelicProtectionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_004", "2024-11-08"⟩ (.ordinary 31) "3"
    "需要迁移的，必须由省、自治区、直辖市人民政府报国务院批准。").literalModel
    "全国重点文物保护单位需要迁移的，必须由省级政府报国务院批准。"
    "仅核对第 31 条第 3 款第二句后段的全国重点迁移审批程序。"
    [.art31p3NationalRelocationStateCouncil]

@[legal_model] def art31p3NatMoveMapping : LegalModel.EnumerationMapping art31p3NatMoveClause :=
  art31p3NatMoveClause.mapSingleExplicit "需要迁移的，必须由省、自治区、直辖市人民政府报国务院批准" [.art31p3NationalRelocationStateCouncil]

@[norm_projection] def art31p3NatMoveProjection : LegalModel.EnumerationProjection art31p3NatMoveClause :=
  art31p3NatMoveMapping.statement .procedure "省、自治区、直辖市人民政府"
    (decode := art31p3NatMoveMapping.decodeExact
      "报国务院批准迁移全国重点文物保护单位"
      "需要迁移的，必须由省、自治区、直辖市人民政府报国务院批准")
    (prerequisites := ["全国重点文物保护单位需要迁移"])

@[legal_model] def art31p3UngradedClause : LegalModel (List RelicProtectionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_004", "2024-11-08"⟩ (.ordinary 31) "3"
    "未定级不可移动文物需要迁移异地保护或者拆除的，应当报省、自治区、直辖市人民政府文物行政部门批准。").literalModel
    "未定级不可移动文物需要迁移异地保护或者拆除的，报省级文物行政部门批准。"
    "仅核对第 31 条第 3 款第三句的未定级不可移动文物移拆审批程序。"
    [.art31p3UngradedRelocationOrDemolition]

@[legal_model] def art31p3UngradedMapping : LegalModel.EnumerationMapping art31p3UngradedClause :=
  art31p3UngradedClause.mapSingleExplicit "未定级不可移动文物需要迁移异地保护或者拆除的，应当报省、自治区、直辖市人民政府文物行政部门批准"
  [.art31p3UngradedRelocationOrDemolition]

@[norm_projection] def art31p3UngradedProjection : LegalModel.EnumerationProjection art31p3UngradedClause :=
  art31p3UngradedMapping.statement .procedure "省、自治区、直辖市人民政府文物行政部门"
    (decode := art31p3UngradedMapping.decodeExact
      "批准未定级不可移动文物迁移异地保护或者拆除"
      "未定级不可移动文物需要迁移异地保护或者拆除的，应当报省、自治区、直辖市人民政府文物行政部门批准")
    (prerequisites := ["未定级不可移动文物需要迁移异地保护或者拆除"])

@[legal_source] def art31p4Source : LawSource.SourceText :=
  .inEdition ⟨"cn_04_004", "2024-11-08"⟩ (.ordinary 31) "4"
    "依照前款规定拆除国有不可移动文物，由文物行政部门监督实施，对具有收藏价值的壁画、雕塑、建筑构件等，由文物行政部门指定的文物收藏单位收藏。"

@[legal_model] def art31p4Clause : LegalModel (List RelicProtectionNormClause) :=
  art31p4Source.literalModel
    "拆除国有不可移动文物由文物行政部门监督实施，具收藏价值的壁画雕塑建筑构件由指定收藏单位收藏。"
    "仅核对第 31 条第 4 款的拆除监督与构件收藏程序。"
    [.art31p4StateRelicDemolitionSupervision]

@[legal_model] def art31p4Mapping : LegalModel.EnumerationMapping art31p4Clause :=
  art31p4Clause.mapSingleExplicit
    "依照前款规定拆除国有不可移动文物，由文物行政部门监督实施，对具有收藏价值的壁画、雕塑、建筑构件等，由文物行政部门指定的文物收藏单位收藏"
    [.art31p4StateRelicDemolitionSupervision]

@[norm_projection] def art31p4Projection : LegalModel.EnumerationProjection art31p4Clause :=
  art31p4Mapping.statement .procedure "文物行政部门"
    (decode := art31p4Mapping.decodeExact
      "监督实施拆除国有不可移动文物；对具有收藏价值的壁画、雕塑、建筑构件等，由文物行政部门指定的文物收藏单位收藏"
      "依照前款规定拆除国有不可移动文物，由文物行政部门监督实施，对具有收藏价值的壁画、雕塑、建筑构件等，由文物行政部门指定的文物收藏单位收藏")
    (prerequisites := ["依照前款规定拆除国有不可移动文物"])

@[legal_source] def art31p5Source : LawSource.SourceText :=
  .inEdition ⟨"cn_04_004", "2024-11-08"⟩ (.ordinary 31) "5"
    "本条规定的原址保护、迁移、拆除所需费用，由建设单位列入建设工程预算。"

@[legal_model] def art31p5Clause : LegalModel (List RelicProtectionNormClause) :=
  art31p5Source.literalModel
    "原址保护、迁移、拆除所需费用由建设单位列入建设工程预算。"
    "仅核对第 31 条第 5 款的费用预算列入义务。"
    [.art31p5BudgetInclusionDuty]

@[legal_model] def art31p5Mapping : LegalModel.EnumerationMapping art31p5Clause :=
  art31p5Clause.mapSingleExplicit "本条规定的原址保护、迁移、拆除所需费用，由建设单位列入建设工程预算" [.art31p5BudgetInclusionDuty]

@[norm_projection] def art31p5Projection : LegalModel.EnumerationProjection art31p5Clause :=
  art31p5Mapping.statement .duty "建设单位"
    (decode := art31p5Mapping.decodeExact
      "将原址保护、迁移、拆除所需费用列入建设工程预算"
      "本条规定的原址保护、迁移、拆除所需费用，由建设单位列入建设工程预算")
    (prerequisites := ["本条规定的原址保护、迁移、拆除"])

@[legal_model] def art42PlanClause : LegalModel (List RelicProtectionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_004", "2024-11-08"⟩ (.ordinary 42) "1"
    "从事考古发掘的单位，为了科学研究进行考古发掘，应当提出发掘计划，报国务院文物行政部门批准；对全国重点文物保护单位的考古发掘计划，应当经国务院文物行政部门审核后报国务院批准。").literalModel
    "科研发掘须提出计划报国务院文物行政部门批准；全国重点须经审核后报国务院批准。"
    "仅核对第 42 条第 1 款前句的科研发掘计划报批程序。"
    [.art42ResearchExcavationApproval]

@[legal_model] def art42PlanMapping : LegalModel.EnumerationMapping art42PlanClause :=
  art42PlanClause.mapSingleExplicit
    "从事考古发掘的单位，为了科学研究进行考古发掘，应当提出发掘计划，报国务院文物行政部门批准；对全国重点文物保护单位的考古发掘计划，应当经国务院文物行政部门审核后报国务院批准"
    [.art42ResearchExcavationApproval]

@[norm_projection] def art42PlanProjection : LegalModel.EnumerationProjection art42PlanClause :=
  art42PlanMapping.statement .procedure "从事考古发掘的单位"
    (decode := art42PlanMapping.decodeExact
      "提出发掘计划，报国务院文物行政部门批准；对全国重点文物保护单位的考古发掘计划，应当经国务院文物行政部门审核后报国务院批准"
      "从事考古发掘的单位，为了科学研究进行考古发掘，应当提出发掘计划，报国务院文物行政部门批准；对全国重点文物保护单位的考古发掘计划，应当经国务院文物行政部门审核后报国务院批准")
    (prerequisites := ["为了科学研究进行考古发掘"])

@[legal_model] def art42ConsultClause : LegalModel (List RelicProtectionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_004", "2024-11-08"⟩ (.ordinary 42) "1"
    "国务院文物行政部门在批准或者审核前，应当征求社会科学研究机构及其他科研机构和有关专家的意见。").literalModel
    "国务院文物行政部门在批准或审核前应当征求社科机构及其他科研机构和有关专家意见。"
    "仅核对第 42 条第 1 款后句的事前征求意见程序。"
    [.art42PriorExpertConsultation]

@[legal_model] def art42ConsultMapping : LegalModel.EnumerationMapping art42ConsultClause :=
  art42ConsultClause.mapSingleExplicit
    "国务院文物行政部门在批准或者审核前，应当征求社会科学研究机构及其他科研机构和有关专家的意见"
    [.art42PriorExpertConsultation]

@[norm_projection] def art42ConsultProjection : LegalModel.EnumerationProjection art42ConsultClause :=
  art42ConsultMapping.statement .procedure "国务院文物行政部门"
    (decode := art42ConsultMapping.decodeExact
      "在批准或者审核前，应当征求社会科学研究机构及其他科研机构和有关专家的意见"
      "国务院文物行政部门在批准或者审核前，应当征求社会科学研究机构及其他科研机构和有关专家的意见")

@[legal_model] def art44p1PlanClause : LegalModel (List RelicProtectionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_004", "2024-11-08"⟩ (.ordinary 44) "1"
    "需要配合进行考古发掘工作的，省、自治区、直辖市人民政府文物行政部门应当在勘探工作的基础上提出发掘计划，报国务院文物行政部门批准。").literalModel
    "配合发掘由省级文物行政部门在勘探基础上提出计划报国务院文物行政部门批准。"
    "仅核对第 44 条第 1 款前句的配合发掘报批程序。"
    [.art44p1CooperatingExcavationApproval]

@[legal_model] def art44p1PlanMapping : LegalModel.EnumerationMapping art44p1PlanClause :=
  art44p1PlanClause.mapSingleExplicit
    "需要配合进行考古发掘工作的，省、自治区、直辖市人民政府文物行政部门应当在勘探工作的基础上提出发掘计划，报国务院文物行政部门批准"
    [.art44p1CooperatingExcavationApproval]

@[norm_projection] def art44p1PlanProjection : LegalModel.EnumerationProjection art44p1PlanClause :=
  art44p1PlanMapping.statement .procedure "省、自治区、直辖市人民政府文物行政部门"
    (decode := art44p1PlanMapping.decodeExact
      "在勘探工作的基础上提出发掘计划，报国务院文物行政部门批准"
      "需要配合进行考古发掘工作的，省、自治区、直辖市人民政府文物行政部门应当在勘探工作的基础上提出发掘计划，报国务院文物行政部门批准")
    (prerequisites := ["需要配合进行考古发掘工作的"])

@[legal_model] def art44p1ConsultClause : LegalModel (List RelicProtectionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_004", "2024-11-08"⟩ (.ordinary 44) "1"
    "国务院文物行政部门在批准前，应当征求社会科学研究机构及其他科研机构和有关专家的意见。").literalModel
    "国务院文物行政部门在批准配合发掘计划前应当征求科研机构和有关专家意见。"
    "仅核对第 44 条第 1 款后句的事前征求意见程序。"
    [.art44p1PriorExpertConsultation]

@[legal_model] def art44p1ConsultMapping : LegalModel.EnumerationMapping art44p1ConsultClause :=
  art44p1ConsultClause.mapSingleExplicit
    "国务院文物行政部门在批准前，应当征求社会科学研究机构及其他科研机构和有关专家的意见"
    [.art44p1PriorExpertConsultation]

@[norm_projection] def art44p1ConsultProjection : LegalModel.EnumerationProjection art44p1ConsultClause :=
  art44p1ConsultMapping.statement .procedure "国务院文物行政部门"
    (decode := art44p1ConsultMapping.decodeExact
      "在批准前，应当征求社会科学研究机构及其他科研机构和有关专家的意见"
      "国务院文物行政部门在批准前，应当征求社会科学研究机构及其他科研机构和有关专家的意见")

@[legal_model] def art44p2RescueClause : LegalModel (List RelicProtectionNormClause) :=
  rescueTrigger.reading.source.literalModel
    "因工期紧迫或自然破坏危险急需抢救发掘的，由省级文物行政部门组织发掘并同时补办审批手续。"
    "仅核对第 44 条第 2 款的抢救发掘与同步补办审批程序。"
    [.art44p2UrgentRescueExcavation]

@[legal_model] def art44p2RescueMapping : LegalModel.EnumerationMapping art44p2RescueClause :=
  art44p2RescueClause.mapSingleExplicit
    "确因建设工期紧迫或者有自然破坏危险，对古文化遗址、古墓葬急需进行抢救发掘的，由省、自治区、直辖市人民政府文物行政部门组织发掘，并同时补办审批手续"
    [.art44p2UrgentRescueExcavation]

@[norm_projection] def art44p2RescueProjection : LegalModel.EnumerationProjection art44p2RescueClause :=
  art44p2RescueMapping.statement .procedure "省、自治区、直辖市人民政府文物行政部门"
    (decode := art44p2RescueMapping.decodeExact
      "组织发掘，并同时补办审批手续"
      "确因建设工期紧迫或者有自然破坏危险，对古文化遗址、古墓葬急需进行抢救发掘的，由省、自治区、直辖市人民政府文物行政部门组织发掘，并同时补办审批手续")
    (prerequisites := ["确因建设工期紧迫或者有自然破坏危险，对古文化遗址、古墓葬急需进行抢救发掘的"])

@[legal_model] def art54p1CentralClause : LegalModel (List RelicProtectionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_004", "2024-11-08"⟩ (.ordinary 54) "1"
    "国务院文物行政部门可以调拨全国的国有馆藏文物。").literalModel
    "国务院文物行政部门可以调拨全国的国有馆藏文物。"
    "仅核对第 54 条第 1 款第一句的全国国有馆藏文物调拨职权。"
    [.art54p1StateCouncilAllocation]

@[legal_model] def art54p1CentralMapping : LegalModel.EnumerationMapping art54p1CentralClause :=
  art54p1CentralClause.mapSingleExplicit "国务院文物行政部门可以调拨全国的国有馆藏文物" [.art54p1StateCouncilAllocation]

@[norm_projection] def art54p1CentralProjection : LegalModel.EnumerationProjection art54p1CentralClause :=
  art54p1CentralMapping.statement .authority "国务院文物行政部门"
    (decode := art54p1CentralMapping.decodeExact
      "调拨全国的国有馆藏文物"
      "国务院文物行政部门可以调拨全国的国有馆藏文物")
    (territorialScope := some "全国的国有馆藏文物")

@[legal_model] def art54p1ProvincialClause : LegalModel (List RelicProtectionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_004", "2024-11-08"⟩ (.ordinary 54) "1"
    "省、自治区、直辖市人民政府文物行政部门可以调拨本行政区域内其主管的国有文物收藏单位馆藏文物").literalModel
    "省级文物行政部门可以调拨本行政区域内其主管的国有文物收藏单位馆藏文物。"
    "仅核对第 54 条第 1 款第二句前段的省级调拨职权。"
    [.art54p1ProvincialAllocation]

@[legal_model] def art54p1ProvincialMapping : LegalModel.EnumerationMapping art54p1ProvincialClause :=
  art54p1ProvincialClause.mapSingleExplicit "省、自治区、直辖市人民政府文物行政部门可以调拨本行政区域内其主管的国有文物收藏单位馆藏文物"
  [.art54p1ProvincialAllocation]

@[norm_projection] def art54p1ProvincialProjection : LegalModel.EnumerationProjection art54p1ProvincialClause :=
  art54p1ProvincialMapping.statement .authority "省、自治区、直辖市人民政府文物行政部门"
    (decode := art54p1ProvincialMapping.decodeExact
      "调拨本行政区域内其主管的国有文物收藏单位馆藏文物"
      "省、自治区、直辖市人民政府文物行政部门可以调拨本行政区域内其主管的国有文物收藏单位馆藏文物")
    (territorialScope := some "本行政区域内其主管的国有文物收藏单位馆藏文物")

@[legal_model] def art54p1FilingClause : LegalModel (List RelicProtectionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_004", "2024-11-08"⟩ (.ordinary 54) "1"
    "调拨国有馆藏一级文物，应当报国务院文物行政部门备案。").literalModel
    "调拨国有馆藏一级文物，应当报国务院文物行政部门备案。"
    "仅核对第 54 条第 1 款第二句后段的一级文物调拨备案义务。"
    [.art54p1FirstGradeAllocationFiling]

@[legal_model] def art54p1FilingMapping : LegalModel.EnumerationMapping art54p1FilingClause :=
  art54p1FilingClause.mapSingleExplicit "调拨国有馆藏一级文物，应当报国务院文物行政部门备案" [.art54p1FirstGradeAllocationFiling]

@[norm_projection] def art54p1FilingProjection : LegalModel.EnumerationProjection art54p1FilingClause :=
  art54p1FilingMapping.statement .duty "省、自治区、直辖市人民政府文物行政部门"
    (decode := art54p1FilingMapping.decodeExact
      "报国务院文物行政部门备案"
      "调拨国有馆藏一级文物，应当报国务院文物行政部门备案")
    (prerequisites := ["调拨国有馆藏一级文物"])

@[legal_source] def art54p2Source : LawSource.SourceText :=
  .inEdition ⟨"cn_04_004", "2024-11-08"⟩ (.ordinary 54) "2"
    "国有文物收藏单位可以申请调拨国有馆藏文物。"

@[legal_model] def art54p2Clause : LegalModel (List RelicProtectionNormClause) :=
  art54p2Source.literalModel
    "国有文物收藏单位可以申请调拨国有馆藏文物。"
    "仅核对第 54 条第 2 款的国有文物收藏单位申请调拨许可。"
    [.art54p2StateCollectionApplyAllocation]

@[legal_model] def art54p2Mapping : LegalModel.EnumerationMapping art54p2Clause :=
  art54p2Clause.mapSingleExplicit "国有文物收藏单位可以申请调拨国有馆藏文物" [.art54p2StateCollectionApplyAllocation]

@[norm_projection] def art54p2Projection : LegalModel.EnumerationProjection art54p2Clause :=
  art54p2Mapping.statement .permission "国有文物收藏单位"
    (decode := art54p2Mapping.decodeExact
      "申请调拨国有馆藏文物"
      "国有文物收藏单位可以申请调拨国有馆藏文物")

@[legal_model] def art56p1FilingClause : LegalModel (List RelicProtectionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_004", "2024-11-08"⟩ (.ordinary 56) "1"
    "国有文物收藏单位之间因举办展览、科学研究等需借用馆藏文物的，应当报主管的文物行政部门备案").literalModel
    "国有文物收藏单位之间借用馆藏文物应当报主管文物行政部门备案。"
    "仅核对第 56 条第 1 款前句的借用备案义务。"
    [.art56p1StateBorrowFiling]

@[legal_model] def art56p1FilingMapping : LegalModel.EnumerationMapping art56p1FilingClause :=
  art56p1FilingClause.mapSingleExplicit "国有文物收藏单位之间因举办展览、科学研究等需借用馆藏文物的，应当报主管的文物行政部门备案" [.art56p1StateBorrowFiling]

@[norm_projection] def art56p1FilingProjection : LegalModel.EnumerationProjection art56p1FilingClause :=
  art56p1FilingMapping.statement .duty "国有文物收藏单位"
    (decode := art56p1FilingMapping.decodeExact
      "报主管的文物行政部门备案"
      "国有文物收藏单位之间因举办展览、科学研究等需借用馆藏文物的，应当报主管的文物行政部门备案")
    (prerequisites := ["因举办展览、科学研究等需借用馆藏文物"])

@[legal_model] def art56p1FirstClause : LegalModel (List RelicProtectionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_004", "2024-11-08"⟩ (.ordinary 56) "1"
    "借用馆藏一级文物的，应当同时报国务院文物行政部门备案。").literalModel
    "借用馆藏一级文物的，应当同时报国务院文物行政部门备案。"
    "仅核对第 56 条第 1 款后句的一级文物同步备案义务。"
    [.art56p1FirstGradeBorrowCentralFiling]

@[legal_model] def art56p1FirstMapping : LegalModel.EnumerationMapping art56p1FirstClause :=
  art56p1FirstClause.mapSingleExplicit "借用馆藏一级文物的，应当同时报国务院文物行政部门备案" [.art56p1FirstGradeBorrowCentralFiling]

@[norm_projection] def art56p1FirstProjection : LegalModel.EnumerationProjection art56p1FirstClause :=
  art56p1FirstMapping.statement .duty "国有文物收藏单位"
    (decode := art56p1FirstMapping.decodeExact
      "同时报国务院文物行政部门备案"
      "借用馆藏一级文物的，应当同时报国务院文物行政部门备案")
    (prerequisites := ["借用馆藏一级文物"])

@[legal_model] def art56p2ApprovalClause : LegalModel (List RelicProtectionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_004", "2024-11-08"⟩ (.ordinary 56) "2"
    "非国有文物收藏单位和其他单位举办展览需借用国有馆藏文物的，应当报主管的文物行政部门批准").literalModel
    "非国有文物收藏单位和其他单位举办展览借用国有馆藏文物应当报主管文物行政部门批准。"
    "仅核对第 56 条第 2 款前句的借用办展报批义务。"
    [.art56p2NonStateExhibitionApproval]

@[legal_model] def art56p2ApprovalMapping : LegalModel.EnumerationMapping art56p2ApprovalClause :=
  art56p2ApprovalClause.mapSingleExplicit "非国有文物收藏单位和其他单位举办展览需借用国有馆藏文物的，应当报主管的文物行政部门批准"
  [.art56p2NonStateExhibitionApproval]

@[norm_projection] def art56p2ApprovalProjection : LegalModel.EnumerationProjection art56p2ApprovalClause :=
  art56p2ApprovalMapping.statement .duty "非国有文物收藏单位和其他单位"
    (decode := art56p2ApprovalMapping.decodeExact
      "报主管的文物行政部门批准"
      "非国有文物收藏单位和其他单位举办展览需借用国有馆藏文物的，应当报主管的文物行政部门批准")
    (prerequisites := ["举办展览需借用国有馆藏文物"])

@[legal_model] def art56p2FirstClause : LegalModel (List RelicProtectionNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_004", "2024-11-08"⟩ (.ordinary 56) "2"
    "借用国有馆藏一级文物的，应当经国务院文物行政部门批准。").literalModel
    "借用国有馆藏一级文物的，应当经国务院文物行政部门批准。"
    "仅核对第 56 条第 2 款后句的一级文物办展借用批准义务。"
    [.art56p2FirstGradeExhibitionCentralApproval]

@[legal_model] def art56p2FirstMapping : LegalModel.EnumerationMapping art56p2FirstClause :=
  art56p2FirstClause.mapSingleExplicit "借用国有馆藏一级文物的，应当经国务院文物行政部门批准" [.art56p2FirstGradeExhibitionCentralApproval]

@[norm_projection] def art56p2FirstProjection : LegalModel.EnumerationProjection art56p2FirstClause :=
  art56p2FirstMapping.statement .duty "非国有文物收藏单位和其他单位"
    (decode := art56p2FirstMapping.decodeExact
      "经国务院文物行政部门批准"
      "借用国有馆藏一级文物的，应当经国务院文物行政部门批准")
    (prerequisites := ["借用国有馆藏一级文物"])

@[legal_model] def art56p3Clause : LegalModel (List RelicProtectionNormClause) :=
  agreement.reading.source.literalModel
    "文物收藏单位之间借用文物的，应当签订借用协议，协议约定的期限不得超过三年。"
    "仅核对第 56 条第 3 款的借用协议及三年期限上限义务。"
    [.art56p3BorrowAgreementThreeYearCap]

@[legal_model] def art56p3Mapping : LegalModel.EnumerationMapping art56p3Clause :=
  art56p3Clause.mapSingleExplicit "文物收藏单位之间借用文物的，应当签订借用协议，协议约定的期限不得超过三年" [.art56p3BorrowAgreementThreeYearCap]

@[norm_projection] def art56p3Projection : LegalModel.EnumerationProjection art56p3Clause :=
  art56p3Mapping.statement .duty "文物收藏单位"
    (decode := art56p3Mapping.decodeExact
      "签订借用协议，协议约定的期限不得超过三年"
      "文物收藏单位之间借用文物的，应当签订借用协议，协议约定的期限不得超过三年")
    (prerequisites := ["之间借用文物"])
    (quantityConstraint := some "期限不得超过三年")

@[legal_model] def art67p1IntroClause : LegalModel (List RelicProtectionNormClause) :=
  privateCollection.reading.source.literalModel
    "文物收藏单位以外的公民、组织可以收藏通过法定五类方式取得的文物。"
    "仅核对第 67 条第 1 款的民间收藏许可统领句。"
    [.art67p1PrivateCollectionIntro]

@[legal_model] def art67p1IntroMapping : LegalModel.EnumerationMapping art67p1IntroClause :=
  art67p1IntroClause.mapSingleExplicit "文物收藏单位以外的公民、组织可以收藏通过下列方式取得的文物：" [.art67p1PrivateCollectionIntro]

@[norm_projection] def art67p1IntroProjection : LegalModel.EnumerationProjection art67p1IntroClause :=
  art67p1IntroMapping.statement .permission "文物收藏单位以外的公民、组织"
    (decode := art67p1IntroMapping.decodeExact
      "可以收藏通过依法继承或者接受赠与、从文物销售单位购买、通过文物拍卖企业购买、公民个人合法所有的文物相互交换或者依法转让、国家规定的其他合法方式取得的文物"
      "文物收藏单位以外的公民、组织可以收藏通过下列方式取得的文物：")

@[legal_model] def art67p1Item1Full : LegalModel (List Provenance) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_004", "2024-11-08"⟩ (.ordinary 67) "1.1"
    "（一）依法继承或者接受赠与；").literalModel
    "第 67 条第 1 款第 1 项完整来源表述（依法继承或者接受赠与）。"
    "覆盖第 67 条第 1 款第 1 项完整原文词项。"
    [.estate, .gift]

@[legal_model] def art67p1Item1FullMapping : LegalModel.EnumerationMapping art67p1Item1Full :=
  art67p1Item1Full.mapSingleExplicit "依法继承或者接受赠与" [.estate, .gift]

@[legal_model] def art67p1Item4Prefix : LegalModel (List Provenance) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_004", "2024-11-08"⟩ (.ordinary 67) "1.4"
    "（四）公民个人合法所有的文物相互交换或者依法转让；").literalModel
    "第 67 条第 1 款第 4 项完整来源表述（含公民个人合法所有的文物前提）。"
    "覆盖第 67 条第 1 款第 4 项完整原文词项。"
    [.personalExchange, .personalTransfer]

@[legal_model] def art67p1Item4PrefixMapping : LegalModel.EnumerationMapping art67p1Item4Prefix :=
  art67p1Item4Prefix.mapSingleExplicit "公民个人合法所有的文物相互交换或者依法转让" [.personalExchange, .personalTransfer]

@[legal_source] def art67p2Source : LawSource.SourceText :=
  .inEdition ⟨"cn_04_004", "2024-11-08"⟩ (.ordinary 67) "2"
    "文物收藏单位以外的公民、组织收藏的前款文物可以依法流通。"

@[legal_model] def art67p2Clause : LegalModel (List RelicProtectionNormClause) :=
  art67p2Source.literalModel
    "文物收藏单位以外的公民、组织收藏的前款文物可以依法流通。"
    "仅核对第 67 条第 2 款的民间收藏文物依法流通许可。"
    [.art67p2PrivateCollectionCirculation]

@[legal_model] def art67p2Mapping : LegalModel.EnumerationMapping art67p2Clause :=
  art67p2Clause.mapSingleExplicit "文物收藏单位以外的公民、组织收藏的前款文物可以依法流通" [.art67p2PrivateCollectionCirculation]

@[norm_projection] def art67p2Projection : LegalModel.EnumerationProjection art67p2Clause :=
  art67p2Mapping.statement .permission "文物收藏单位以外的公民、组织"
    (decode := art67p2Mapping.decodeExact
      "可以依法流通其收藏的前款文物"
      "文物收藏单位以外的公民、组织收藏的前款文物可以依法流通")
    (prerequisites := ["收藏的文物属于前款规定的合法方式取得"])

end CnLaw.Semantics.CulturalRelics.Protection
