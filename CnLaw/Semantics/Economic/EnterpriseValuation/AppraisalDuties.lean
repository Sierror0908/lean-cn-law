import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《中华人民共和国企业国有资产法》资产评估
2008-10-28 通过，2009-05-01 施行。第5条、第47至50条。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_6a3dd482326441218db10e2fff8af13b.html

先区分国家出资企业与评估条款列明的主体，再按同一事项核对评估、
委托和报告。最后分别检查提供资料的一方与受托方，不推断合同效力或赔偿。
-/

namespace CnLaw.Semantics.Economic.EnterpriseValuation.AppraisalDuties
open CnLaw CnLaw.Organization

/-- 仅表示第5条的企业类型。参股指已核定属于参股类别，不以持股比例推算。 -/
@[legal_model, legal_non_action] inductive Kind where
  | soleEnterprise | soleCompany | controlled | participating
  deriving DecidableEq

@[legal_model] def invested : LegalModel (List Kind) :=
  ⟨{ source := ⟨⟨.registered "cn_05_042", "2009-05-01", 5, "1"⟩,
        "本法所称国家出资企业，是指国家出资的国有独资企业、国有独资公司，以及国有资本控股公司、国有资本参股公司。"⟩
     methods := [.literal]
     conclusion := "在国家出资的前提下，参股公司也在定义内。"
     scopeNote := "仅核本法所称国家出资企业，不推定各条对四类一律适用。" },
   [.soleEnterprise, .soleCompany, .controlled, .participating]⟩

@[legal_model] def investedTerms : LegalModel.EnumerationMapping invested :=
  { entries := [("国有独资企业", [.soleEnterprise]), ("国有独资公司", [.soleCompany]),
                ("国有资本控股公司", [.controlled]), ("国有资本参股公司", [.participating])] }

@[legal_model] def covered : LegalModel (List Kind) :=
  ⟨{ source := ⟨⟨.registered "cn_05_042", "2009-05-01", 47, "1"⟩,
        "国有独资企业、国有独资公司和国有资本控股公司合并、分立、改制，转让重大财产，以非货币财产对外投资，清算或者有法律、行政法规以及企业章程规定应当进行资产评估的其他情形的，应当按照规定对有关资产进行评估。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨invested.reading.source, .relatedProvision, "对照国家出资企业的定义。"⟩]
     conclusion := "本条单列两类独资主体和控股公司。"
     scopeNote := "参股公司是否另负评估义务须另查。" },
   [.soleEnterprise, .soleCompany, .controlled]⟩

@[legal_model] def coveredTerms : LegalModel.EnumerationMapping covered :=
  { entries := [("国有独资企业", [.soleEnterprise]), ("国有独资公司", [.soleCompany]),
                ("国有资本控股公司", [.controlled])] }

/-- 在第5条四类中，精确刻画两条主体范围之差。 -/
theorem scope_difference (k : Kind) :
    (k ∈ invested.expected ∧ k ∉ covered.expected) ↔ k = .participating := by
  cases k <;> decide

/-- 对已知为国家出资企业者，none 表示具体类别尚未核定。 -/
@[legal_model] def subject : LegalModel (Option Kind → FactStatus) :=
  ⟨{ source := covered.reading.source
     methods := [.literal]
     conclusion := "按第47条的明列主体判断。"
     scopeNote := "仅核主体，不据此认定具体事项须评估。"
     externalFacts := ["企业法定类型。"] },
   fun k => match k with
   | none => .undetermined
   | some t => .ofBool (decide (t ∈ covered.expected))⟩

/-- 第47条六种明列行为可以同时发生。其他情形须有具体规范依据。 -/
@[legal_model, legal_action] inductive Event where
  | merger | split | restructuring | majorTransfer | inKindInvestment | liquidation
  deriving DecidableEq

@[legal_model] def events : LegalModel (List Event) :=
  ⟨{ source := covered.reading.source
     methods := [.literal]
     conclusion := "重大限定转让的财产，非货币限定对外投资的财产。"
     scopeNote := "此处只列具体行为，其他应评估情形另核。" },
   [.merger, .split, .restructuring, .majorTransfer, .inKindInvestment, .liquidation]⟩

@[legal_model] def eventTerms : LegalModel.EnumerationMapping events :=
  { entries := [("合并", [.merger]), ("分立", [.split]), ("改制", [.restructuring]),
                ("转让重大财产", [.majorTransfer]), ("以非货币财产对外投资", [.inKindInvestment]),
                ("清算", [.liquidation])] }

@[legal_model] def actionMap : LegalModel (Event → List Shared.ActionVocabulary.Action) :=
  ⟨{ source := events.reading.source
     methods := [.literal]
     conclusion := "合并和改制涉及组织变更，分立涉及拆分，转让涉及财产转移，清算只取实施行为。"
     scopeNote := "共享动词不决定触发条件，具体行为以本条为限。" },
   fun e => match e with
   | .merger | .restructuring => [.change]
   | .split => [.divide]
   | .majorTransfer => [.convey]
   | .inKindInvestment => [.invest]
   | .liquidation => [.conduct]⟩

/-- 同一事项逐项取证。末项指已核准法律、行政法规以及企业章程规定的其他应评估情形。 -/
@[legal_model] structure Matter where
  merger : FactStatus
  split : FactStatus
  restructuring : FactStatus
  transfer : FactStatus
  significant : FactStatus
  outwardInvestment : FactStatus
  nonMonetary : FactStatus
  liquidation : FactStatus
  otherRequired : FactStatus

@[legal_model] def occurs : LegalModel (Matter → Event → FactStatus) :=
  ⟨{ source := events.reading.source
     methods := [.literal]
     conclusion := "转让与重大性须同时具备，对外投资须核实所用财产性质。"
     scopeNote := "不自行设定重大财产金额门槛。"
     externalFacts := ["各行为、标的重大性与出资财产性质。"] },
   fun m e => match e with
   | .merger => m.merger
   | .split => m.split
   | .restructuring => m.restructuring
   | .majorTransfer => m.transfer.and m.significant
   | .inKindInvestment => m.outwardInvestment.and m.nonMonetary
   | .liquidation => m.liquidation⟩

@[legal_model] def assessment : LegalModel (Option Kind → Matter → FactStatus) :=
  ⟨{ source := events.reading.source
     methods := [.literal]
     conclusion := "主体在列且至少一项事由成立时，触发本条按规定评估的要求。"
     scopeNote := "只判本条触发条件，具体实施及配套规范的适用另核。"
     externalFacts := ["其他应评估情形是否有适用依据，未查明时保留未定。"] },
   fun k m => (subject.expected k).and
     (events.expected.foldr (fun e rest => (occurs.expected m e).or rest) m.otherRequired)⟩

theorem triggers_iff (k : Option Kind) (m : Matter) :
    assessment.expected k m = .established ↔
      subject.expected k = .established ∧
      (m.merger = .established ∨ m.split = .established ∨ m.restructuring = .established ∨
       (m.transfer = .established ∧ m.significant = .established) ∨
       (m.outwardInvestment = .established ∧ m.nonMonetary = .established) ∨
       m.liquidation = .established ∨ m.otherRequired = .established) := by
  have disj (a b : FactStatus) : a.or b = .established ↔
      a = .established ∨ b = .established := by cases a <;> cases b <;> decide
  simp [assessment, events, occurs, disj, FactStatus.and_eq_established_iff]

theorem unknown_kind (m : Matter) :
    assessment.expected none m =
      (FactStatus.undetermined.and (assessment.expected (some .controlled) m)) := by
  change FactStatus.undetermined.and _ = FactStatus.undetermined.and (FactStatus.established.and _)
  rw [FactStatus.established_and]

theorem participation_limit (m : Matter) :
    assessment.expected (some .participating) m = .negated := by rfl

/-- 单独发生转让时，其他法定事由可以独立触发。 -/
theorem transfer_boundary (major other : FactStatus) :
    assessment.expected (some .soleEnterprise)
      ⟨.negated, .negated, .negated, .established, major, .negated, .undetermined,
       .negated, other⟩ = major.or other := by
  cases major <;> cases other <;> decide

/-- 同一评估的委托和报告证据。须报决定与实际已决定分开。 -/
@[legal_model] structure Engagement where
  commissioned : FactStatus
  lawfullyFormed : FactStatus
  qualified : FactStatus
  investorDecisionRequired : FactStatus
  reportedToInvestor : FactStatus

/-- 输出依次为未按要求委托、应报告、应报而未报。 -/
@[legal_model] structure Checks where
  defectiveAppointment : FactStatus
  reportingDuty : FactStatus
  missingReport : FactStatus
  deriving DecidableEq

@[legal_model] def appointment : LegalModel (Option Kind → Engagement → Checks) :=
  ⟨{ source := ⟨⟨.registered "cn_05_042", "2009-05-01", 48, "1"⟩,
        "国有独资企业、国有独资公司和国有资本控股公司应当委托依法设立的符合条件的资产评估机构进行资产评估；涉及应当报经履行出资人职责的机构决定的事项的，应当将委托资产评估机构的情况向履行出资人职责的机构报告。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨covered.reading.source, .relatedProvision, "沿用相同的三类主体。"⟩]
     conclusion := "应委托依法设立且符合条件的机构。事项须报经履行出资人职责的机构决定时，还要向其报告委托情况。"
     scopeNote := "在有关资产评估事项中核查，不要求先有决定，也不以委托合规为报告前提。"
     externalFacts := ["委托、机构设立和资格、法定决定权限及向该机构报告委托情况的事实。"] },
   fun k e =>
     let applies := subject.expected k
     let duty := applies.and e.investorDecisionRequired
     ⟨applies.and (e.commissioned.and (e.lawfullyFormed.and e.qualified)).not,
      duty, duty.and e.reportedToInvestor.not⟩⟩

theorem proper_appointment (e : Engagement) :
    (appointment.expected (some .controlled) e).defectiveAppointment = .negated ↔
      e.commissioned = .established ∧ e.lawfullyFormed = .established ∧
      e.qualified = .established := by
  have neg (a : FactStatus) : a.not = .negated ↔ a = .established := by cases a <;> decide
  simp [appointment, subject, covered, FactStatus.ofBool, FactStatus.established_and, neg, FactStatus.and_eq_established_iff]

theorem omitted_report (k : Option Kind) (e : Engagement) :
    (appointment.expected k e).missingReport = .established ↔
      (subject.expected k = .established ∧ e.investorDecisionRequired = .established) ∧
      e.reportedToInvestor = .negated := by
  have neg (a : FactStatus) : a.not = .established ↔ a = .negated := by cases a <;> decide
  simp [appointment, FactStatus.and_eq_established_iff, neg]

/-- 已完成合格委托仍可能漏报，决定权限待核也不能排除漏报。 -/
theorem independent_report (d : FactStatus) :
    appointment.expected (some .soleCompany)
      ⟨.established, .established, .established, d, .negated⟩ = ⟨.negated, d, d⟩ := by
  cases d <;> decide

theorem unknown_client (e : Engagement) :
    (appointment.expected none e).reportingDuty = .negated ↔
      e.investorDecisionRequired = .negated := by
  change FactStatus.undetermined.and e.investorDecisionRequired = .negated ↔ _
  cases e.investorDecisionRequired <;> decide

/-- 同一清算事项已触发评估，是否须报委托情况仍取决于决定权限。 -/
theorem liquidation_and_report (m : Matter) (e : Engagement)
    (h : m.liquidation = .established) :
    assessment.expected (some .controlled) m = .established ∧
    (appointment.expected (some .controlled) e).reportingDuty = e.investorDecisionRequired := by
  constructor
  · rw [triggers_iff]
    exact ⟨by decide, by simp [h]⟩
  · exact FactStatus.established_and _

/-- 第49条企业本身以外的三种任职身份。 -/
@[legal_model, legal_non_action] inductive Office where
  | director | supervisor | seniorManager
  deriving DecidableEq

@[legal_model] def offices : LegalModel (List Office) :=
  ⟨{ source := ⟨⟨.registered "cn_05_042", "2009-05-01", 49, "1"⟩,
        "国有独资企业、国有独资公司、国有资本控股公司及其董事、监事、高级管理人员应当向资产评估机构如实提供有关情况和资料，不得与资产评估机构串通评估作价。"⟩
     methods := [.literal]
     conclusion := "三种职务均与企业本身并列承担本条义务。"
     scopeNote := "限本条列明企业的任职人员。" },
   [.director, .supervisor, .seniorManager]⟩

@[legal_model] def officeTerms : LegalModel.EnumerationMapping offices :=
  { entries := [("董事", [.director]), ("监事", [.supervisor]), ("高级管理人员", [.seniorManager])] }

/-- 对同一对象分别核实身份、如实提供和串通事实。 -/
@[legal_model] structure Provider where
  isEnterprise : FactStatus
  servesAs : Office → FactStatus
  truthfulInformation : FactStatus
  truthfulMaterials : FactStatus
  collusion : FactStatus

/-- 分别输出未如实提供、串通作价两项违反状态。 -/
@[legal_model] def disclosure : LegalModel (Option Kind → Provider → FactStatus × FactStatus) :=
  ⟨{ source := offices.reading.source
     methods := [.literal, .systematic]
     supporting := [⟨covered.reading.source, .relatedProvision, "本条列明同样三类企业。"⟩]
     conclusion := "企业或其任一列明人员均须如实提供情况和资料，另禁与评估机构串通作价。"
     scopeNote := "逐人核查，不将一人的行为归给其他人。"
     externalFacts := ["身份、向评估机构提供的情况和资料、与之串通评估作价的事实。"] },
   fun k p =>
     let actor := offices.expected.foldr (fun o rest => (p.servesAs o).or rest) p.isEnterprise
     let applies := (subject.expected k).and actor
     (applies.and (p.truthfulInformation.and p.truthfulMaterials).not, applies.and p.collusion)⟩

theorem collusion_iff (k : Option Kind) (p : Provider) :
    (disclosure.expected k p).2 = .established ↔
      (subject.expected k = .established ∧
       (p.servesAs .director = .established ∨ p.servesAs .supervisor = .established ∨
        p.servesAs .seniorManager = .established ∨ p.isEnterprise = .established)) ∧
      p.collusion = .established := by
  have disj (a b : FactStatus) : a.or b = .established ↔
      a = .established ∨ b = .established := by cases a <;> cases b <;> decide
  simp [disclosure, offices, disj, FactStatus.and_eq_established_iff]

theorem distinct_breaches (i m c : FactStatus) :
    disclosure.expected (some .controlled) ⟨.established, fun _ => .negated, i, m, c⟩ =
      ((i.and m).not, c) := by
  cases i <;> cases m <;> cases c <;> decide

theorem unknown_employer (p : Provider) :
    (disclosure.expected none p).1 ≠ .established ∧
    (disclosure.expected none p).2 ≠ .established := by
  simp [disclosure, FactStatus.and_eq_established_iff, subject]

/-- 同一受托评估中分别核实机构、工作人员身份和报告出具者。 -/
@[legal_model] structure Appraiser where
  agency : FactStatus
  staff : FactStatus
  entrusted : FactStatus
  issuedOwnReport : FactStatus
  followsLaw : FactStatus
  followsRegulations : FactStatus
  followsStandards : FactStatus
  independent : FactStatus
  objective : FactStatus
  impartial : FactStatus

/-- 首项为违反受托执业要求，次项为对所出报告负责。 -/
@[legal_model] def professional : LegalModel (Appraiser → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_042", "2009-05-01", 50, "1"⟩,
        "资产评估机构及其工作人员受托评估有关资产，应当遵守法律、行政法规以及评估执业准则，独立、客观、公正地对受托评估的资产进行评估。资产评估机构应当对其出具的评估报告负责。"⟩
     methods := [.literal]
     conclusion := "受托执业要求同时约束机构与工作人员，第二句单列机构对自身出具的报告负责。"
     scopeNote := "不从报告责任推定执业违规，不排除工作人员依其他规定承担责任。"
     externalFacts := ["身份、受托和出具报告事实、各项执业要求履行情况。"] },
   fun a =>
     let duty := (a.agency.or a.staff).and a.entrusted
     let proper := a.followsLaw.and (a.followsRegulations.and (a.followsStandards.and
       (a.independent.and (a.objective.and a.impartial))))
     (duty.and proper.not, a.agency.and a.issuedOwnReport)⟩

theorem practice_breach (a : Appraiser) :
    (professional.expected a).1 = .established ↔
      ((a.agency = .established ∨ a.staff = .established) ∧ a.entrusted = .established) ∧
      (a.followsLaw = .negated ∨ a.followsRegulations = .negated ∨
       a.followsStandards = .negated ∨ a.independent = .negated ∨
       a.objective = .negated ∨ a.impartial = .negated) := by
  have disj (x y : FactStatus) : x.or y = .established ↔
      x = .established ∨ y = .established := by cases x <;> cases y <;> decide
  have fail (x y : FactStatus) : x.and y = .negated ↔
      x = .negated ∨ y = .negated := by cases x <;> cases y <;> decide
  have neg (x : FactStatus) : x.not = .established ↔ x = .negated := by cases x <;> decide
  simp [professional, FactStatus.and_eq_established_iff, disj, neg, fail]

theorem report_responsibility (a : Appraiser) :
    (professional.expected a).2 = .established ↔
      a.agency = .established ∧ a.issuedOwnReport = .established := by
  exact FactStatus.and_eq_established_iff _ _

example : professional.expected
    ⟨.negated, .established, .established, .negated, .established, .established,
     .established, .negated, .established, .established⟩ = (.established, .negated) := by decide

-- 相邻条文的主体部分相同，单查计算结果不能识别误引。按核对过的条序回归。
example :
    [invested.reading.source.provision.article, covered.reading.source.provision.article,
     appointment.reading.source.provision.article, offices.reading.source.provision.article,
     professional.reading.source.provision.article] = [5, 47, 48, 49, 50] := by decide

end CnLaw.Semantics.Economic.EnterpriseValuation.AppraisalDuties
