import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国民法典》第一百六十九、一百七十条：转委托代理与职务代理

2020-05-28 通过、2021-01-01 施行的《中华人民共和国民法典》总则编
（`cn_03_001`，`corpus/civil_code_general.md`）第一百六十九条、第一百七十条：
转委托第三人代理应当取得被代理人的同意或者追认；经同意或追认的，被代理人可以就代理事务
直接指示转委托的第三人，代理人仅就第三人的选任以及对第三人的指示承担责任；未经同意或者追认的，
代理人应当对转委托第三人的行为承担责任，但紧急情况下为维护被代理人利益需要转委托的除外。
执行法人或者非法人组织工作任务的人员，就其职权范围内的事项，以法人或者非法人组织名义实施的
民事法律行为，对法人或者非法人组织发生效力；法人或者非法人组织对人员职权范围的限制，
不得对抗善意相对人。

本模块只核上述条文明列的转委托同意/追认、紧急例外、授权转委托后果与职务代理效果归属；
转委托是否符合“需要”、紧急情况与善意认定、选任或指示是否存在过错、损害与责任范围等，
由外部事实或审理者核定。第168条自己代理、第171条无权代理、第172条表见代理等另核，本模块不重复。
本模块不认定立法缺陷。
-/

namespace CnLaw.Semantics.CivilCommercial.AgencySubagencyEmployment

open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取成立的通用展开"]
private theorem either_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定成立的通用展开"]
private theorem not_established_iff (s : FactStatus) :
    s.not = .established ↔ s = .negated := by
  cases s <;> decide

@[legal_auxiliary "三值否定为否定的通用展开"]
private theorem not_negated_iff (s : FactStatus) :
    s.not = .negated ↔ s = .established := by
  cases s <;> decide

@[legal_auxiliary "三值合取否定的通用展开"]
private theorem and_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

/-! ## 一、第一百六十九条：转委托的同意或追认 -/

@[legal_model] structure SubagencyConsentFacts where
  /-- 被代理人同意转委托。 -/
  principalConsent : FactStatus
  /-- 被代理人追认转委托。 -/
  principalRatification : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art169SubagencyAuthorization :
    LegalModel (SubagencyConsentFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 169 "1"
       "代理人需要转委托第三人代理的，应当取得被代理人的同意或者追认。"
     methods := [.literal]
     conclusion := "代理人需要转委托第三人代理的，应当取得被代理人的同意或者追认；同意与追认任一成立即视为取得授权，二者均否定时未取得授权，存在待查且无成立项时保持待定。"
     scopeNote := "只核转委托是否取得被代理人的同意或追认；转委托是否符合‘需要’、同意或追认的具体意思表示由外部事实或审理者核定。"
     externalFacts := ["被代理人是否同意转委托，是否追认转委托。"] },
   fun f => f.principalConsent.or f.principalRatification⟩

theorem art169_subagency_authorization_exact (f : SubagencyConsentFacts) :
    art169SubagencyAuthorization.expected f =
      f.principalConsent.or f.principalRatification := rfl

theorem art169_subagency_authorization_iff (f : SubagencyConsentFacts) :
    art169SubagencyAuthorization.expected f = .established ↔
      f.principalConsent = .established ∨
        f.principalRatification = .established := by
  simp [art169SubagencyAuthorization, either_iff]

theorem art169_subagency_authorization_negated_iff (f : SubagencyConsentFacts) :
    art169SubagencyAuthorization.expected f = .negated ↔
      f.principalConsent = .negated ∧
        f.principalRatification = .negated := by
  simp [art169SubagencyAuthorization, FactStatus.or_eq_negated_iff]

theorem art169_subagency_authorization_edges :
    art169SubagencyAuthorization.expected ⟨.established, .negated⟩ = .established ∧
    art169SubagencyAuthorization.expected ⟨.negated, .established⟩ = .established ∧
    art169SubagencyAuthorization.expected ⟨.negated, .negated⟩ = .negated ∧
    art169SubagencyAuthorization.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

/-! ## 二、第一百六十九条第二款：经同意或追认的转委托后果 -/

@[legal_model] structure AuthorizedSubagencyFacts where
  /-- 转委托经被代理人同意或者追认。 -/
  authorizedSubagency : FactStatus
  /-- 在第三人的选任上存在过失或者不当。 -/
  breachInSelection : FactStatus
  /-- 对第三人的指示存在过失或者不当。 -/
  breachInInstruction : FactStatus
  deriving DecidableEq, Repr

/-- 第一分量记录被代理人可以直接指示第三人；第二分量记录原代理人就选任或指示承担责任的根据。 -/
@[legal_model] def art169AuthorizedSubagency :
    LegalModel (AuthorizedSubagencyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 169 "2"
       "转委托代理经被代理人同意或者追认的，被代理人可以就代理事务直接指示转委托的第三人，代理人仅就第三人的选任以及对第三人的指示承担责任。"
     methods := [.literal]
     conclusion := "转委托代理经被代理人同意或者追认的，被代理人可以就代理事务直接指示转委托的第三人；原代理人仅就第三人的选任以及对第三人的指示承担责任，不因第三人的其他行为承担超出选任、指示范围的责任。"
     scopeNote := "第一分量只在转委托经同意或追认时产生被代理人直接指示许可；第二分量仅核原代理人就选任或指示承担责任的根据，实际损害、过错程度与责任范围由外部核定。"
     externalFacts := ["转委托是否经被代理人同意或者追认，第三人的选任是否存在过失或不当，对第三人的指示是否存在过失或不当。"] },
   fun f =>
     let selectionOrInstruction :=
       f.breachInSelection.or f.breachInInstruction
     (f.authorizedSubagency,
       f.authorizedSubagency.and selectionOrInstruction)⟩

theorem art169_authorized_subagency_exact (f : AuthorizedSubagencyFacts) :
    art169AuthorizedSubagency.expected f =
      (f.authorizedSubagency,
        f.authorizedSubagency.and
          (f.breachInSelection.or f.breachInInstruction)) := rfl

theorem art169_authorized_subagency_direct_instruction_iff
    (f : AuthorizedSubagencyFacts) :
    (art169AuthorizedSubagency.expected f).1 = .established ↔
      f.authorizedSubagency = .established := by
  simp [art169AuthorizedSubagency]

theorem art169_authorized_subagency_liability_iff
    (f : AuthorizedSubagencyFacts) :
    (art169AuthorizedSubagency.expected f).2 = .established ↔
      f.authorizedSubagency = .established ∧
        (f.breachInSelection = .established ∨
          f.breachInInstruction = .established) := by
  simp [art169AuthorizedSubagency, FactStatus.and_eq_established_iff, either_iff]

theorem art169_authorized_subagency_liability_negated_iff
    (f : AuthorizedSubagencyFacts) :
    (art169AuthorizedSubagency.expected f).2 = .negated ↔
      f.authorizedSubagency = .negated ∨
        (f.breachInSelection = .negated ∧
          f.breachInInstruction = .negated) := by
  simp [art169AuthorizedSubagency, and_negated_iff,
    FactStatus.or_eq_negated_iff]

theorem art169_authorized_subagency_edges :
    (art169AuthorizedSubagency.expected
      ⟨.established, .negated, .negated⟩).1 = .established ∧
    (art169AuthorizedSubagency.expected
      ⟨.established, .negated, .negated⟩).2 = .negated ∧
    (art169AuthorizedSubagency.expected
      ⟨.established, .established, .negated⟩).2 = .established ∧
    (art169AuthorizedSubagency.expected
      ⟨.established, .undetermined, .negated⟩).2 = .undetermined ∧
    (art169AuthorizedSubagency.expected
      ⟨.negated, .established, .established⟩).2 = .negated := by
  decide

/-! ## 三、第一百六十九条第三款：未经同意或追认的责任与紧急例外 -/

@[legal_model] structure UnauthorizedSubagencyFacts where
  /-- 转委托已经被代理人同意或者追认。 -/
  authorizedSubagency : FactStatus
  /-- 紧急情况下代理人为维护被代理人利益需要转委托。 -/
  emergencyToProtectPrincipalInterest : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art169UnauthorizedSubagencyLiability :
    LegalModel (UnauthorizedSubagencyFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 169 "3"
       "转委托代理未经被代理人同意或者追认的，代理人应当对转委托的第三人的行为承担责任；但是，在紧急情况下代理人为了维护被代理人的利益需要转委托第三人代理的除外。"
     methods := [.literal]
     conclusion := "转委托未经被代理人同意或者追认的，代理人应当对转委托第三人的行为承担责任；但紧急情况下代理人为维护被代理人利益需要转委托的除外。"
     scopeNote := "只核未经同意或追认时原代理人对第三人行为承担责任的基础与紧急例外；是否紧急、是否为维护被代理人利益及第三人行为造成的具体责任由外部事实或审理者核定。"
     externalFacts := ["转委托是否经被代理人同意或者追认，是否属于紧急情况下为维护被代理人利益需要转委托。"] },
   fun f =>
     f.authorizedSubagency.not.and
       f.emergencyToProtectPrincipalInterest.not⟩

theorem art169_unauthorized_subagency_exact (f : UnauthorizedSubagencyFacts) :
    art169UnauthorizedSubagencyLiability.expected f =
      f.authorizedSubagency.not.and
        f.emergencyToProtectPrincipalInterest.not := rfl

theorem art169_unauthorized_subagency_iff (f : UnauthorizedSubagencyFacts) :
    art169UnauthorizedSubagencyLiability.expected f = .established ↔
      f.authorizedSubagency = .negated ∧
        f.emergencyToProtectPrincipalInterest = .negated := by
  simp [art169UnauthorizedSubagencyLiability,
    FactStatus.and_eq_established_iff, not_established_iff]

theorem art169_unauthorized_subagency_negated_iff (f : UnauthorizedSubagencyFacts) :
    art169UnauthorizedSubagencyLiability.expected f = .negated ↔
      f.authorizedSubagency = .established ∨
        f.emergencyToProtectPrincipalInterest = .established := by
  simp [art169UnauthorizedSubagencyLiability, and_negated_iff, not_negated_iff]

theorem art169_unauthorized_subagency_edges :
    art169UnauthorizedSubagencyLiability.expected ⟨.negated, .negated⟩ = .established ∧
    art169UnauthorizedSubagencyLiability.expected ⟨.negated, .established⟩ = .negated ∧
    art169UnauthorizedSubagencyLiability.expected ⟨.established, .negated⟩ = .negated ∧
    art169UnauthorizedSubagencyLiability.expected ⟨.negated, .undetermined⟩ = .undetermined ∧
    art169UnauthorizedSubagencyLiability.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

/-! ## 四、第一百七十条：职务代理与职权范围限制不得对抗善意相对人 -/

@[legal_model] structure EmploymentAgencyFacts where
  /-- 执行法人或者非法人组织工作任务的人员。 -/
  performsWorkTasks : FactStatus
  /-- 事项属于通常职权范围，先不扣除组织内部限制。 -/
  withinOfficialAuthority : FactStatus
  /-- 以法人或者非法人组织的名义实施。 -/
  inOrganizationName : FactStatus
  /-- 本次行为实际超出组织对该人员适用的内部限制。 -/
  exceedsInternalLimit : FactStatus
  /-- 相对人善意（不知道且不应当知道限制）。 -/
  counterpartyGoodFaith : FactStatus
  deriving DecidableEq, Repr

/-- 第一分量记录对法人或者非法人组织发生直接效力；第二分量记录职权范围限制不得对抗善意相对人。
第二分量只检验内部限制能否对抗相对人。第一分量仍要求事项属于通常职权且以组织名义实施。 -/
@[legal_model] def art170EmploymentAgency :
    LegalModel (EmploymentAgencyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 170 "1"
       "执行法人或者非法人组织工作任务的人员，就其职权范围内的事项，以法人或者非法人组织的名义实施的民事法律行为，对法人或者非法人组织发生效力。"
     methods := [.literal, .systematic]
     conclusion := "执行法人或者非法人组织工作任务的人员，就其职权范围内的事项，以法人或者非法人组织名义实施的民事法律行为，对法人或者非法人组织发生效力；法人或者非法人组织对执行其工作任务的人员职权范围的限制不得对抗善意相对人。"
     scopeNote := "只核第一百七十条职务代理直接效果与职权限制不得对抗善意相对人的规则；是否执行工作任务、通常职权范围、本次行为是否超内部限制与善意由审理者核定。合同场景参照合同编通则解释第二十一条，组织对相对人知道或应当知道限制负举证责任。客观越权时另核表见代理等事由。"
     supporting := [
       ⟨.inEdition ⟨"cn_03_001", "2021-01-01"⟩ 170 "2"
         "法人或者非法人组织对执行其工作任务的人员职权范围的限制，不得对抗善意相对人。",
         .relatedProvision, "第二款规定职权范围限制不得对抗善意相对人。"⟩,
       ⟨.inEdition ⟨"civil_code_contract_general_interp", "2023-05-23"⟩ 21 "1"
         "法人、非法人组织的工作人员就超越其职权范围的事项以法人、非法人组织的名义订立合同，相对人主张该合同对法人、非法人组织发生效力并由其承担违约责任的，人民法院不予支持。但是，法人、非法人组织有过错的，人民法院可以参照民法典第一百五十七条的规定判决其承担相应的赔偿责任。前述情形，构成表见代理的，人民法院应当依据民法典第一百七十二条的规定处理。",
         .authoritativeInterpretation, "订约事项超出通常职权时另核表见代理及过错责任。"⟩,
       ⟨.inEdition ⟨"civil_code_contract_general_interp", "2023-05-23"⟩ 21 "3"
         "合同所涉事项未超越依据前款确定的职权范围，但是超越法人、非法人组织对工作人员职权范围的限制，相对人主张该合同对法人、非法人组织发生效力并由其承担违约责任的，人民法院应予支持。但是，法人、非法人组织举证证明相对人知道或者应当知道该限制的除外。",
         .authoritativeInterpretation, "订约事项属于通常职权时，区分内部越限及相对人知道或应当知道限制的情形。"⟩]
     externalFacts := ["人员是否执行法人或者非法人组织工作任务，事项是否属于通常职权，是否以组织名义实施，本次行为是否超出适用的内部限制，相对人是否善意。"] },
   fun f =>
     let internalLimitAllows := f.exceedsInternalLimit.not.or f.counterpartyGoodFaith
     let directEffect := f.performsWorkTasks.and
       (f.withinOfficialAuthority.and (f.inOrganizationName.and internalLimitAllows))
     let nonassertable := f.performsWorkTasks.and
       (f.exceedsInternalLimit.and f.counterpartyGoodFaith)
     (directEffect, nonassertable)⟩

theorem art170_employment_agency_exact (f : EmploymentAgencyFacts) :
    art170EmploymentAgency.expected f =
      (f.performsWorkTasks.and
        (f.withinOfficialAuthority.and
          (f.inOrganizationName.and (f.exceedsInternalLimit.not.or f.counterpartyGoodFaith))),
       f.performsWorkTasks.and (f.exceedsInternalLimit.and f.counterpartyGoodFaith)) := rfl

theorem art170_employment_direct_effect_iff (f : EmploymentAgencyFacts) :
    (art170EmploymentAgency.expected f).1 = .established ↔
      f.performsWorkTasks = .established ∧
        f.withinOfficialAuthority = .established ∧
        f.inOrganizationName = .established ∧
        (f.exceedsInternalLimit = .negated ∨ f.counterpartyGoodFaith = .established) := by
  simp only [art170EmploymentAgency, either_iff, FactStatus.and_eq_established_iff,
    FactStatus.not_eq_established_iff]

theorem art170_employment_direct_effect_negated_iff (f : EmploymentAgencyFacts) :
    (art170EmploymentAgency.expected f).1 = .negated ↔
      f.performsWorkTasks = .negated ∨
        f.withinOfficialAuthority = .negated ∨
        f.inOrganizationName = .negated ∨
        (f.exceedsInternalLimit = .established ∧ f.counterpartyGoodFaith = .negated) := by
  simp only [art170EmploymentAgency, and_negated_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_negated_iff]

theorem art170_restriction_nonassertable_iff (f : EmploymentAgencyFacts) :
    (art170EmploymentAgency.expected f).2 = .established ↔
      f.performsWorkTasks = .established ∧
        f.exceedsInternalLimit = .established ∧
          f.counterpartyGoodFaith = .established := by
  simp [art170EmploymentAgency, FactStatus.and_eq_established_iff]

theorem art170_restriction_nonassertable_negated_iff (f : EmploymentAgencyFacts) :
    (art170EmploymentAgency.expected f).2 = .negated ↔
      f.performsWorkTasks = .negated ∨
        f.exceedsInternalLimit = .negated ∨
          f.counterpartyGoodFaith = .negated := by
  simp [art170EmploymentAgency, and_negated_iff]

/-- 本次超内部限制和善意均已确认时，第二款的判断仍取决于是否执行工作任务。
第一款另需通常职权和组织名义，不能从第二款成立直接推出。 -/
theorem art170_restriction_subject_exact (work scope inName : FactStatus) :
    art170EmploymentAgency.expected ⟨work, scope, inName, .established, .established⟩ =
      (work.and (scope.and inName), work) := by
  cases work <;> cases scope <;> cases inName <;> decide

theorem art170_employment_edges :
    art170EmploymentAgency.expected
      ⟨.established, .established, .established, .negated, .negated⟩ = (.established, .negated) ∧
    art170EmploymentAgency.expected
      ⟨.established, .established, .established, .negated, .undetermined⟩ = (.established, .negated) ∧
    art170EmploymentAgency.expected
      ⟨.established, .established, .established, .established, .established⟩ = (.established, .established) ∧
    art170EmploymentAgency.expected
      ⟨.established, .established, .established, .established, .negated⟩ = (.negated, .negated) ∧
    art170EmploymentAgency.expected
      ⟨.established, .negated, .established, .established, .established⟩ = (.negated, .established) ∧
    art170EmploymentAgency.expected
      ⟨.undetermined, .established, .established, .established, .established⟩ = (.undetermined, .undetermined) ∧
    art170EmploymentAgency.expected
      ⟨.negated, .established, .established, .established, .established⟩ = (.negated, .negated) ∧
    art170EmploymentAgency.expected
      ⟨.negated, .negated, .established, .established, .established⟩ = (.negated, .negated) ∧
    art170EmploymentAgency.expected
      ⟨.established, .undetermined, .established, .established, .established⟩ = (.undetermined, .established) ∧
    art170EmploymentAgency.expected
      ⟨.established, .established, .negated, .established, .established⟩ = (.negated, .established) ∧
    art170EmploymentAgency.expected
      ⟨.established, .established, .established, .undetermined, .negated⟩ = (.undetermined, .negated) ∧
    art170EmploymentAgency.expected
      ⟨.established, .established, .established, .established, .undetermined⟩ = (.undetermined, .undetermined) ∧
    art170EmploymentAgency.expected
      ⟨.established, .established, .established, .undetermined, .established⟩ = (.established, .undetermined) := by
  decide

-- 逐模型核对主法源条号与款号，防止条文错位。
example :
    [(art169SubagencyAuthorization.reading.source.provision.article.base,
        art169SubagencyAuthorization.reading.source.provision.paragraph),
      (art169AuthorizedSubagency.reading.source.provision.article.base,
        art169AuthorizedSubagency.reading.source.provision.paragraph),
      (art169UnauthorizedSubagencyLiability.reading.source.provision.article.base,
        art169UnauthorizedSubagencyLiability.reading.source.provision.paragraph),
      (art170EmploymentAgency.reading.source.provision.article.base,
        art170EmploymentAgency.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(169, "1"), (169, "2"), (169, "3"), (170, "1")] := rfl

example :
    [art169SubagencyAuthorization.reading, art169AuthorizedSubagency.reading,
      art169UnauthorizedSubagencyLiability.reading, art170EmploymentAgency.reading].map
        (fun r => r.supporting.map
          (fun s => (s.source.provision.article.base, s.source.provision.paragraph))) =
      [[], [], [], [(170, "2"), (21, "1"), (21, "3")]] := rfl

end CnLaw.Semantics.CivilCommercial.AgencySubagencyEmployment
