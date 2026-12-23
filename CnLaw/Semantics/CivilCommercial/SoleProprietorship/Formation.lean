import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.CivilCommercial.SoleProprietorship.Liquidation

/-!
# 个人独资企业的设立审查与投资人责任财产

《中华人民共和国个人独资企业法》1999-08-30 通过，2000-01-01 施行。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_519614134f3c4afa9d7cd373b5491fdb.html

先按第8、11、16条核对同一设立申请，再按第12条区分应作的处理和收件后的日数。
第2、18条只就适用本法的企业债务判断责任依据，最后接入第29、31条的普通清算结果。
按分计额。未核事实保留未定，矛盾证据须在相应事实项输入未定。
-/

namespace CnLaw.Semantics.SoleProprietorship.Formation
open CnLaw CnLaw.Organization

/-- 第8条五项条件。第四项的场所和经营条件在取值时分别查明。 -/
@[legal_model, legal_non_action] inductive Requirement where
  | soleNaturalPerson
  | lawfulName
  | declaredContribution
  | premisesAndConditions
  | personnel
  deriving DecidableEq, Repr

@[legal_model] def requirements : LegalModel (List Requirement) :=
  ⟨{ source := ⟨⟨.registered "cn_03_014", "1999-08-30", 8, "1"⟩,
        "设立个人独资企业应当具备下列条件："⟩
     methods := [.literal]
     supporting := [
       ⟨⟨⟨.registered "cn_03_014", "1999-08-30", 8, "1.1"⟩, "（一）投资人为一个自然人；"⟩,
         .relatedProvision, "人数与自然人身份须同时符合。"⟩,
       ⟨⟨⟨.registered "cn_03_014", "1999-08-30", 8, "1.2"⟩, "（二）有合法的企业名称；"⟩,
         .relatedProvision, "包括第11条的符合性要求。"⟩,
       ⟨⟨⟨.registered "cn_03_014", "1999-08-30", 8, "1.3"⟩, "（三）有投资人申报的出资；"⟩,
         .relatedProvision, "不另设最低出资额。"⟩,
       ⟨⟨⟨.registered "cn_03_014", "1999-08-30", 8, "1.4"⟩,
         "（四）有固定的生产经营场所和必要的生产经营条件；"⟩, .relatedProvision, "两部分并列。"⟩,
       ⟨⟨⟨.registered "cn_03_014", "1999-08-30", 8, "1.5"⟩, "（五）有必要的从业人员。"⟩,
         .relatedProvision, "人员必要性另核。"⟩]
     conclusion := "应当具备的五项按合取处理。"
     scopeNote := "只列第8条，投资人禁限另查。" },
   [.soleNaturalPerson, .lawfulName, .declaredContribution, .premisesAndConditions, .personnel]⟩

@[legal_model] def requirementTerms : LegalModel.EnumerationMapping requirements :=
  { entries := [("投资人为一个自然人", [.soleNaturalPerson]), ("有合法的企业名称", [.lawfulName]),
      ("有投资人申报的出资", [.declaredContribution]),
      ("有固定的生产经营场所和必要的生产经营条件", [.premisesAndConditions]),
      ("有必要的从业人员", [.personnel])] }

@[legal_model] def nameFit : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := requirements.reading.source.atPosition 11 "1"
       "个人独资企业的名称应当与其责任形式及从事的营业相符合。"
     methods := [.literal]
     conclusion := "及连接两个独立要求，任一不符即不满足本条。"
     scopeNote := "不涵盖其他名称登记要求。"
     externalFacts := ["与责任形式相符、与所从事的营业相符。"] },
   fun form business => form.and business⟩

theorem name_failure_iff (f b : FactStatus) :
    nameFit.expected f b = .negated ↔ f = .negated ∨ b = .negated := by
  cases f <;> cases b <;> decide

/-- 同一申请的事实。其余名称要求含名称存在，不重复输入第11条的判断。 -/
@[legal_model] structure Application where
  oneNaturalPerson : FactStatus
  matchesForm : FactStatus
  matchesBusiness : FactStatus
  otherNameRequirements : FactStatus
  declared : FactStatus
  fixedPremises : FactStatus
  necessaryConditions : FactStatus
  necessaryStaff : FactStatus

@[legal_model] def formation : LegalModel (Application → FactStatus) :=
  ⟨{ source := requirements.reading.source
     methods := [.literal, .systematic]
     supporting := requirements.reading.supporting ++
       [⟨nameFit.reading.source, .relatedProvision, "第2项的名称须符合第11条。"⟩]
     conclusion := "依次核五项，名称的其他合法性和第11条均须成立，固定场所不能代替必要条件。"
     scopeNote := "只判断五项是否具备，不推定申请材料完备。"
     externalFacts := ["投资人身份和人数、名称、申报出资、场所、生产经营条件与人员。"] },
   fun a => FactStatus.all (requirements.expected.map fun
     | .soleNaturalPerson => a.oneNaturalPerson
     | .lawfulName => (nameFit.expected a.matchesForm a.matchesBusiness).and a.otherNameRequirements
     | .declaredContribution => a.declared
     | .premisesAndConditions => a.fixedPremises.and a.necessaryConditions
     | .personnel => a.necessaryStaff)⟩

theorem formation_iff (a : Application) :
    formation.expected a = .established ↔
      a.oneNaturalPerson = .established ∧ a.matchesForm = .established ∧
      a.matchesBusiness = .established ∧ a.otherNameRequirements = .established ∧
      a.declared = .established ∧ a.fixedPremises = .established ∧
      a.necessaryConditions = .established ∧ a.necessaryStaff = .established := by
  simp [formation, requirements, nameFit, FactStatus.all, FactStatus.and_eq_established_iff,
    and_assoc]

/-- 在以投资人身份申请的场景，核对两类规范是否禁止该人从事营利性活动。 -/
@[legal_model] def barred : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := requirements.reading.source.atPosition 16 "1"
       "法律、行政法规禁止从事营利性活动的人，不得作为投资人申请设立个人独资企业。"
     methods := [.literal]
     conclusion := "任一类规范有适用的禁止即触发，不能要求两者同时禁止。"
     scopeNote := "只核投资人申请资格，不评价代理人或受托管理人的资格。"
     externalFacts := ["法律禁止、行政法规禁止从事营利性活动。"] },
   fun statute regulation => statute.or regulation⟩

theorem bar_iff (s r : FactStatus) :
    barred.expected s r = .established ↔ s = .established ∨ r = .established := by
  cases s <;> cases r <;> decide

/-- 两组法定处理义务和是否仍在第12条日数内，均不表示实际履行。 -/
@[legal_model] structure Decision where
  registerAndIssue : FactStatus
  refuseWithWrittenReasons : FactStatus
  withinLimit : FactStatus
  deriving DecidableEq, Repr

/-- 限已经收到设立申请文件、进入本法实体判断的登记机关。
other 为其余法定条件。elapsed 为自收到文件起已核定的计期日数，收件时为零。 -/
@[legal_model] def decision : LegalModel
    (Application → FactStatus → FactStatus → FactStatus → Option Nat → Decision) :=
  ⟨{ source := requirements.reading.source.atPosition 12 "1"
       "登记机关应当在收到设立申请文件之日起十五日内，对符合本法规定条件的，予以登记，发给营业执照；对不符合本法规定条件的，不予登记，并应当给予书面答复，说明理由。"
     methods := [.literal, .systematic]
     supporting := [⟨formation.reading.source, .relatedProvision, "五项基本条件。"⟩,
       ⟨barred.reading.source, .relatedProvision, "申请人不得属于禁入者。"⟩]
     conclusion := "两种处理均受十五日约束，内含第十五日。日数本身不决定应否登记。"
     scopeNote := "不把待补正等同于不符合实体条件。不判其他规范下是否及时或是否已答复。"
     assumptions := ["只比较已折算的法定日数，不自行推算起算日、假日及顺延。"]
     externalFacts := ["设立条件、两类禁令、其余法定条件及收件后的计期日数。"] },
   fun a s r other elapsed =>
     let ok := (formation.expected a).and ((barred.expected s r).not.and other)
     ⟨ok, ok.not, match elapsed with
       | none => .undetermined
       | some d => .ofBool (decide (d ≤ 15))⟩⟩

theorem registration_iff (a : Application) (s r o : FactStatus) (d : Option Nat) :
    (decision.expected a s r o d).registerAndIssue = .established ↔
      formation.expected a = .established ∧ s = .negated ∧ r = .negated ∧ o = .established := by
  change ((formation.expected a).and ((barred.expected s r).not.and o)) = _ ↔ _
  rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff]
  cases s <;> cases r <;> simp [barred, FactStatus.or, FactStatus.not]

theorem refusal_iff (a : Application) (s r o : FactStatus) (d : Option Nat) :
    (decision.expected a s r o d).refuseWithWrittenReasons = .established ↔
      formation.expected a = .negated ∨ s = .established ∨ r = .established ∨ o = .negated := by
  change ((formation.expected a).and ((barred.expected s r).not.and o)).not = _ ↔ _
  cases formation.expected a <;> cases s <;> cases r <;> cases o <;> decide

theorem pending_bar (a : Application) (h : formation.expected a = .established) (d : Option Nat) :
    (decision.expected a .undetermined .negated .established d).registerAndIssue = .undetermined ∧
    (decision.expected a .undetermined .negated .established d).refuseWithWrittenReasons =
      .undetermined := by
  simp [decision, h, barred, FactStatus.and, FactStatus.or, FactStatus.not]

theorem time_iff (a : Application) (s r o : FactStatus) (d : Option Nat) :
    ((decision.expected a s r o d).withinLimit = .established ↔ ∃ n, d = some n ∧ n ≤ 15) ∧
    ((decision.expected a s r o d).withinLimit = .negated ↔ ∃ n, d = some n ∧ 15 < n) ∧
    ((decision.expected a s r o d).withinLimit = .undetermined ↔ d = none) := by
  cases d with
  | none => simp [decision]
  | some n =>
    by_cases h : n ≤ 15 <;> simp [decision, h, FactStatus.ofBool] <;> omega

theorem deadline_edges (a : Application) (s r o : FactStatus) :
    (decision.expected a s r o (some 14)).withinLimit = .established ∧
    (decision.expected a s r o (some 15)).withinLimit = .established ∧
    (decision.expected a s r o (some 16)).withinLimit = .negated := by
  exact ⟨rfl, rfl, rfl⟩

/-- 就一笔债务核第2条的一般责任。主体或适用范围未确认时不作反向推断。 -/
@[legal_model] def personalBasis : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := requirements.reading.source.atPosition 2 "1"
       "本法所称个人独资企业，是指依照本法在中国境内设立，由一个自然人投资，财产为投资人个人所有，投资人以其个人财产对企业债务承担无限责任的经营实体。"
     methods := [.literal]
     conclusion := "对本法企业的投资人，企业债务触发个人财产无限责任，不按申报出资额封顶。"
     scopeNote := "仅取定义中的责任规则。主体不符时不判断其责任，债务不属于企业时仅否定本条依据。"
     externalFacts := ["被核查人确为适用本法的个人独资企业投资人、该笔债务属于该企业。"] },
   fun investor enterpriseDebt =>
     if investor = .established then enterpriseDebt else .undetermined⟩

theorem personal_trigger (i d : FactStatus) :
    personalBasis.expected i d = .established ↔ i = .established ∧ d = .established := by
  cases i <;> cases d <;> decide

/-- 第18条的明示要件与能否据本条确定家庭共有财产承担无限责任分别输出。 -/
@[legal_model] def familyBasis : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := requirements.reading.source.atPosition 18 "1"
       "个人独资企业投资人在申请企业设立登记时明确以其家庭共有财产作为个人出资的，应当依法以家庭共有财产对企业债务承担无限责任。"
     methods := [.literal, .systematic]
     supporting := [⟨personalBasis.reading.source, .relatedProvision, "一般责任与本条特别财产依据分查。"⟩]
     conclusion := "同一明示须在设立申请时作出且内容为以家庭共有财产作为个人出资。欠缺明示不能反推免责。"
     scopeNote := "第二项仅作肯定性归责，不能确定时未决。不判断家庭成员个人债务、财产权属或执行范围。"
     externalFacts := ["投资人身份、企业债务、该表述是否在申请设立时作出、其内容是否明确指向家庭共有财产作为个人出资。"] },
   fun investor debt atApplication explicitFamily =>
     let stated := atApplication.and explicitFamily
     (stated, if (personalBasis.expected investor debt).and stated = .established
       then .established else .undetermined)⟩

theorem family_trigger (i d t f : FactStatus) :
    (familyBasis.expected i d t f).2 = .established ↔
      i = .established ∧ d = .established ∧ t = .established ∧ f = .established := by
  simp [familyBasis, FactStatus.and_eq_established_iff, personal_trigger, and_assoc]

theorem wrong_actor (i d t f : FactStatus) (h : i ≠ .established) :
    personalBasis.expected i d = .undetermined ∧
    (familyBasis.expected i d t f).2 = .undetermined := by
  cases i <;> cases t <;> cases f <;> first | contradiction | exact ⟨rfl, rfl⟩

theorem no_inferred_exemption (t f : FactStatus)
    (h : t ≠ .established ∨ f ≠ .established) :
    personalBasis.expected .established .established = .established ∧
    (familyBasis.expected .established .established t f).2 = .undetermined := by
  cases t <;> cases f <;> simp_all [familyBasis, personalBasis, FactStatus.and]

open CnLaw.Semantics.SoleProprietorshipLiquidation

/-- 普通清算中，以仍须清偿的正缺口作为待核企业债务。
结论是适用第18条的依据，不预断第28条请求事实或实际受偿额。 -/
theorem family_shortfall (route : Route) (d : Debts) (a : Nat) (p : Plan)
    (h : allocate route d a = some p) (i t f : FactStatus) :
    (familyBasis.expected i (.ofBool (decide (0 < p.shortfall))) t f).2 = .established ↔
      i = .established ∧ a < d.total ∧ t = .established ∧ f = .established := by
  have hs := (conservation _ _ _ _ h).2.2.1
  rw [family_trigger]
  by_cases hp : 0 < p.shortfall <;> simp [hp, ← hs, FactStatus.ofBool]

/-- 只变动可分财产，差一分有责任依据，足额或再多一分均无正缺口可据此归责。 -/
theorem shortfall_edges (d : Debts) (a : Nat) (h : d.total = a + 1) :
    let check := fun assets =>
      (allocate .investor d assets).map fun p =>
        (familyBasis.expected .established (.ofBool (decide (0 < p.shortfall)))
          .established .established).2
    check a = some .established ∧ check (a+1) = some .undetermined ∧
      check (a+2) = some .undetermined := by
  intro check
  have eq (n : Nat) : check n =
      some (if n < d.total then .established else .undetermined) := by
    unfold check
    cases hn : allocate .investor d n with
    | none => exact absurd ((allocate_none_iff _ _ _).mp hn) (by decide)
    | some p =>
      have hs := (conservation _ _ _ _ hn).2.2.1
      by_cases hp : 0 < p.shortfall <;>
        simp [familyBasis, personalBasis, FactStatus.and, FactStatus.ofBool, ← hs, hp]
  rw [eq, eq, eq, h]
  simp

example : decision.expected
    ⟨.established, .established, .established, .established, .established,
     .established, .negated, .established⟩ .negated .negated .established (some 15) =
      ⟨.negated, .established, .established⟩ := by decide

example : familyBasis.expected .established .established .negated .established =
    (.negated, .undetermined) := by decide

-- 条号错移不会改变运算，独立核对各规则及五个分项的法源位置。
example :
    [personalBasis.reading.source, requirements.reading.source, nameFit.reading.source,
     decision.reading.source, barred.reading.source, familyBasis.reading.source].map
       (fun s => s.provision.article) = [2, 8, 11, 12, 16, 18] ∧
    requirements.reading.supporting.map
       (fun s => (s.source.provision.article, s.source.provision.paragraph)) =
       [(8, "1.1"), (8, "1.2"), (8, "1.3"), (8, "1.4"), (8, "1.5")] := by decide

/-! ## NormVerify 逐条核验投影（第 2、8、11、12、16、18 条） -/

/-- 第2条个人独资企业法定定义。 -/
@[legal_model, legal_non_action] inductive Art2Definition where
  | statutoryDefinition
  deriving DecidableEq, Repr

@[legal_model] def art2Scope : LegalModel (List Art2Definition) :=
  personalBasis.withExpected [.statutoryDefinition]

@[legal_model] def art2Mapping : LegalModel.EnumerationMapping art2Scope :=
  art2Scope.mapSingle "本法所称个人独资企业，是指依照本法在中国境内设立，由一个自然人投资，财产为投资人个人所有，投资人以其个人财产对企业债务承担无限责任的经营实体"

@[norm_projection] def art2Projection : LegalModel.EnumerationProjection art2Scope :=
  art2Mapping.statement .composition "个人独资企业"
    (decode := art2Mapping.decodeWrapped "本法所称个人独资企业，")

/-- 第8条设立条件统领句与五项明列条件投影。 -/
@[legal_model, legal_non_action] inductive Art8LeadClause where
  | mustMeetConditions
  deriving DecidableEq, Repr

@[legal_model] def art8LeadScope : LegalModel (List Art8LeadClause) :=
  requirements.withExpected [.mustMeetConditions]

@[legal_model] def art8LeadMapping : LegalModel.EnumerationMapping art8LeadScope :=
  art8LeadScope.mapSingle "设立个人独资企业应当具备下列条件"

@[norm_projection] def art8LeadProjection : LegalModel.EnumerationProjection art8LeadScope :=
  art8LeadMapping.statement .duty "设立个人独资企业的申请人"
    (decode := art8LeadMapping.decodeExact
      "应当具备下列条件：投资人为一个自然人；有合法的企业名称；有投资人申报的出资；有固定的生产经营场所和必要的生产经营条件；有必要的从业人员"
      "设立个人独资企业应当具备下列条件")
    (prerequisites := ["设立个人独资企业"])

@[norm_projection] def art8ItemsProjection : LegalModel.EnumerationProjection requirements :=
  requirementTerms.statement .duty "设立个人独资企业的申请人"
    (decode := requirementTerms.decodeStrippedSplit "；" (dropPre := "应当具备下列条件："))
    (prerequisites := ["设立个人独资企业"])

/-- 第8条全文五项设立条件完整法源词项映射（覆盖完整官方条文）。 -/
@[legal_model] def art8FullItemsScope : LegalModel (List Requirement) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_014", "1999-08-30"⟩ 8 "1"
    "设立个人独资企业应当具备下列条件：\n（一）投资人为一个自然人；\n（二）有合法的企业名称；\n（三）有投资人申报的出资；\n（四）有固定的生产经营场所和必要的生产经营条件；\n（五）有必要的从业人员。").literalModel
    "设立个人独资企业应当具备五项法定条件。"
    "对应第8条完整官方正文（五项明列条件）。"
    [.soleNaturalPerson, .lawfulName, .declaredContribution, .premisesAndConditions, .personnel]

@[legal_model] def art8FullItemsMapping : LegalModel.EnumerationMapping art8FullItemsScope :=
  art8FullItemsScope.mapAtoms
    [("投资人为一个自然人", .soleNaturalPerson),
     ("有合法的企业名称", .lawfulName),
     ("有投资人申报的出资", .declaredContribution),
     ("有固定的生产经营场所和必要的生产经营条件", .premisesAndConditions),
     ("有必要的从业人员", .personnel)]

/-- 第11条企业名称符合性义务。 -/
@[legal_model, legal_non_action] inductive Art11NameDuty where
  | matchFormAndBusiness
  deriving DecidableEq, Repr

@[legal_model] def art11Scope : LegalModel (List Art11NameDuty) :=
  nameFit.withExpected [.matchFormAndBusiness]

@[legal_model] def art11Mapping : LegalModel.EnumerationMapping art11Scope :=
  art11Scope.mapSingle "个人独资企业的名称应当与其责任形式及从事的营业相符合"

@[norm_projection] def art11Projection : LegalModel.EnumerationProjection art11Scope :=
  art11Mapping.statement .duty "个人独资企业"
    (decode := art11Mapping.decodeWrapped "个人独资企业的")

/-- 第12条登记机关十五日审查登记或书面说明理由不予登记程序。 -/
@[legal_model, legal_non_action] inductive Art12RegistrationProcedure where
  | registerOrRefuseWithinFifteenDays
  deriving DecidableEq, Repr

@[legal_model] def art12Scope : LegalModel (List Art12RegistrationProcedure) :=
  decision.withExpected [.registerOrRefuseWithinFifteenDays]

@[legal_model] def art12Mapping : LegalModel.EnumerationMapping art12Scope :=
  art12Scope.mapSingle "登记机关应当在收到设立申请文件之日起十五日内，对符合本法规定条件的，予以登记，发给营业执照；对不符合本法规定条件的，不予登记，并应当给予书面答复，说明理由"

@[norm_projection] def art12Projection : LegalModel.EnumerationProjection art12Scope :=
  art12Mapping.statement .procedure "登记机关"
    (decode := art12Mapping.decodeExact
      "在收到设立申请文件之日起十五日内，对符合本法规定条件的予以登记并发给营业执照；对不符合本法规定条件的不予登记，并应当给予书面答复，说明理由"
      "登记机关应当在收到设立申请文件之日起十五日内，对符合本法规定条件的，予以登记，发给营业执照；对不符合本法规定条件的，不予登记，并应当给予书面答复，说明理由")
    (prerequisites := ["收到设立申请文件"])
    (proceduralTiming := some "收到设立申请文件之日起十五日内")
    (quantityConstraint := some "十五日")

/-- 第16条禁止从事营利性活动人员不得申请设立个人独资企业。 -/
@[legal_model, legal_non_action] inductive Art16EligibilityBar where
  | barredFromApplying
  deriving DecidableEq, Repr

@[legal_model] def art16Scope : LegalModel (List Art16EligibilityBar) :=
  barred.withExpected [.barredFromApplying]

@[legal_model] def art16Mapping : LegalModel.EnumerationMapping art16Scope :=
  art16Scope.mapSingle "法律、行政法规禁止从事营利性活动的人，不得作为投资人申请设立个人独资企业"

@[norm_projection] def art16Projection : LegalModel.EnumerationProjection art16Scope :=
  art16Mapping.statement .prohibition "法律、行政法规禁止从事营利性活动的人"
    (decode := art16Mapping.decodeWrapped "法律、行政法规禁止从事营利性活动的人，")

/-- 第18条明示以家庭共有财产出资的无限责任。 -/
@[legal_model, legal_non_action] inductive Art18FamilyLiability where
  | unlimitedFamilyPropertyLiability
  deriving DecidableEq, Repr

@[legal_model] def art18Scope : LegalModel (List Art18FamilyLiability) :=
  familyBasis.withExpected [.unlimitedFamilyPropertyLiability]

@[legal_model] def art18Mapping : LegalModel.EnumerationMapping art18Scope :=
  art18Scope.mapSingle "个人独资企业投资人在申请企业设立登记时明确以其家庭共有财产作为个人出资的，应当依法以家庭共有财产对企业债务承担无限责任"

@[norm_projection] def art18Projection : LegalModel.EnumerationProjection art18Scope :=
  art18Mapping.statement .duty "个人独资企业投资人"
    (decode := art18Mapping.decodeWrapped "个人独资企业投资人在申请企业设立登记时明确以其家庭共有财产作为个人出资的，应当")
    (prerequisites := ["在申请企业设立登记时明确以其家庭共有财产作为个人出资"])

end CnLaw.Semantics.SoleProprietorship.Formation
