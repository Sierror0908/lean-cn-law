import CnLaw.Semantics.Constitutional.MacaoBasicLaw.Common
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations

/-!
# 《中华人民共和国澳门特别行政区基本法》第二章：中央和澳门特别行政区的关系（第 12–23 条）

- **正式法名**：中华人民共和国澳门特别行政区基本法（全国目录 `cn_02_024`）
- **版本与施行日期**：1993-03-31 通过并公布，1999-12-20 施行
- **已建模条款**：第 12 条至第 23 条（共 12 条）
- **阅读导航**：
  1. 第 12 条：澳门特区的法律地位（享有高度自治权的地方行政区域，直辖于中央人民政府）；
  2. 第 13 条：外交事务管理权归中央人民政府、外交部驻澳机构及中央授权特区处理对外事务；
  3. 第 14 条：防务归中央人民政府，社会治安归澳门特区政府；
  4. 第 15 条：中央人民政府依照本法任免行政长官、政府主要官员和检察长；
  5. 第 16 条：澳门特区行政管理权边界；
  6. 第 17 条：澳门特区立法权、报全国人大常委会备案（不影响生效）与常委会征询基本法委员会后“只发回不修改”、立即失效且原则无溯及力的合宪性审查机制；
  7. 第 18 条：澳门特区实行法律体系、附件三全国性法律增减双征询与范围限制、战争/紧急状态中央人民政府命令实施全国性法律；
  8. 第 19 条：独立司法权与终审权、原有审判权限制、国防外交等国家行为无管辖权及行政长官证明文件（须先取中央人民政府证明书）的约束力链条；
  9. 第 20 条：全国人大、全国人大常委会或中央人民政府授予的其他权力；
  10. 第 21 条：澳门居民中中国公民依法参与国家事务管理与选出澳门全国人大代表；
  11. 第 22 条：中央各部门及各省区市不得干预特区自治事务、在澳设机构双同意批准、驻澳机构人员守法、内地人员入澳批准与定居人数征询、特区驻京办；
  12. 第 23 条：澳门特区自行立法禁止七类危害国家安全及境外政治联系行为的宪制义务。
-/

namespace CnLaw.Semantics.Constitutional.MacaoBasicLaw.CentralSarRelations

open CnLaw CnLaw.Organization CnLaw.LegalModel
open CnLaw.Semantics.Constitutional.MacaoBasicLaw.Common
open CnLaw.Semantics.OrganizationAuthority (npcOrgId npcscOrgId stateCouncilOrgId)

/-! ## 第 12 条：直辖于中央人民政府的高度自治地方行政区域 -/

/-- 第 12 条宪制地位要素。 -/
@[legal_model] structure Art12StatusFacts where
  isLocalAdminRegionOfPrc : FactStatus
  enjoysHighAutonomy : FactStatus
  directlyUnderCentralGovt : FactStatus
  deriving DecidableEq, Repr

/-- 第 12 条：澳门特区是中华人民共和国的一个享有高度自治权的地方行政区域，直辖于中央人民政府。 -/
@[legal_model] def art12ConstitutionalStatus : LegalModel (Art12StatusFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 12) "1" "澳门特别行政区是中华人民共和国的一个享有高度自治权的地方行政区域，直辖于中央人民政府。")
    "第12条同时确定澳门特区的三项宪制属性：地方行政区域、享有高度自治权、直辖于中央人民政府。"
    "不隶属于任何省、自治区或直辖市（参见第22条第1款）。"
    (fun f => FactStatus.all [f.isLocalAdminRegionOfPrc, f.enjoysHighAutonomy, f.directlyUnderCentralGovt])

theorem art12_status_conjunction (f : Art12StatusFacts) :
    (art12ConstitutionalStatus.expected f = .established ↔
      f.isLocalAdminRegionOfPrc = .established ∧
      f.enjoysHighAutonomy = .established ∧
      f.directlyUnderCentralGovt = .established) ∧
    (art12ConstitutionalStatus.expected f = .negated ↔
      f.isLocalAdminRegionOfPrc = .negated ∨
      f.enjoysHighAutonomy = .negated ∨
      f.directlyUnderCentralGovt = .negated) := by
  constructor
  · simp only [art12ConstitutionalStatus, LegalModel.literal, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [art12ConstitutionalStatus, LegalModel.literal, all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]

/-! ## 第 13 条：外交事务与对外事务分工 -/

/-- 第 13 条区分的两类涉外事务：外交事务与中央授权的有关对外事务。 -/
@[legal_model, legal_non_action] inductive Art13ExternalDomain where
  | diplomaticAffairs      -- 外交事务
  | authorizedExternal     -- 有关的对外事务
  deriving DecidableEq, Repr

@[legal_model] def art13ExternalDomains : LegalModel (List Art13ExternalDomain) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 13) "1" "中央人民政府负责管理与澳门特别行政区有关的外交事务。")
    "第13条区分由中央人民政府（及外交部驻澳机构）负责的外交事务，与中央授权澳门特区依照本法自行处理的有关对外事务。"
    "对外事务具体规则见第七章第135至142条。"
    [.diplomaticAffairs, .authorizedExternal]
    (methods := [.literal, .systematic])
    (supporting := [
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 13) "2" "中华人民共和国外交部在澳门设立机构处理外交事务。")
        "第13条第2款明定外交部在澳门设立机构处理外交事务。",
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 13) "3" "中央人民政府授权澳门特别行政区依照本法自行处理有关的对外事务。")
        "第13条第3款明定中央人民政府授权澳门特区自行处理有关对外事务。"
    ])

@[legal_model] def art13ExternalDomainsMap : LegalModel.EnumerationMapping art13ExternalDomains :=
  art13ExternalDomains.mapAtoms [
    ("外交事务", .diplomaticAffairs),
    ("有关的对外事务", .authorizedExternal)
  ]

/-- 第 13 条涉外事务管辖归属核定事实。 -/
@[legal_model] structure Art13CompetenceFacts where
  domain : Art13ExternalDomain
  handledByCentralOrMfaOffice : FactStatus
  authorizedByCentralPerBasicLaw : FactStatus
  handledByMacaoSar : FactStatus
  deriving DecidableEq, Repr

/-- 第 13 条：外交事务须由中央人民政府或外交部驻澳机构处理；有关对外事务须经中央授权并由澳门特区依本法自行处理。 -/
@[legal_model] def art13CompetenceCheck : LegalModel (Art13CompetenceFacts → FactStatus) :=
  art13ExternalDomains.withExpected
    (fun f =>
      match f.domain with
      | .diplomaticAffairs => f.handledByCentralOrMfaOffice
      | .authorizedExternal => FactStatus.and f.authorizedByCentralPerBasicLaw f.handledByMacaoSar)
    (conclusion := "外交事务由中央人民政府及外交部驻澳机构管理，澳门特区仅在中央人民政府依本法授权范围内处理有关对外事务。")

theorem art13_diplomatic_vs_external_split (c a s : FactStatus) :
    art13CompetenceCheck.expected ⟨.diplomaticAffairs, c, a, s⟩ = c ∧
    (art13CompetenceCheck.expected ⟨.authorizedExternal, c, a, s⟩ = .established ↔
      a = .established ∧ s = .established) ∧
    (art13CompetenceCheck.expected ⟨.authorizedExternal, c, a, s⟩ = .negated ↔
      a = .negated ∨ s = .negated) := by
  exact ⟨rfl, FactStatus.and_eq_established_iff a s, and_eq_negated_iff a s⟩

/-! ## 第 14 条：防务与社会治安分工 -/

/-- 第 14 条区分防务与社会治安两项职能。 -/
@[legal_model, legal_non_action] inductive Art14SecurityDomain where
  | defense      -- 防务
  | publicOrder  -- 社会治安
  deriving DecidableEq, Repr

@[legal_model] def art14SecurityDomains : LegalModel (List Art14SecurityDomain) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 14) "1" "中央人民政府负责管理澳门特别行政区的防务。")
    "第14条严格划分防务归中央人民政府负责管理、社会治安归澳门特别行政区政府负责维持。"
    "驻军在特区政府请求下协助维持社会治安和救助灾害另见《澳门特别行政区驻军法》。"
    [.defense, .publicOrder]
    (methods := [.literal, .systematic])
    (supporting := [
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 14) "2" "澳门特别行政区政府负责维持澳门特别行政区的社会治安。")
        "第14条第2款明定特区政府维持社会治安职责。"
    ])

@[legal_model] def art14SecurityDomainsMap : LegalModel.EnumerationMapping art14SecurityDomains :=
  art14SecurityDomains.mapAtoms [
    ("防务", .defense),
    ("社会治安", .publicOrder)
  ]

/-- 第 14 条职责归属主体。 -/
@[legal_model, legal_non_action] inductive Art14ResponsibleAuthority where
  | centralGovt -- 中央人民政府
  | macaoSarGov -- 澳门特别行政区政府
  deriving DecidableEq, Repr

@[legal_model] def art14Authorities : LegalModel (List Art14ResponsibleAuthority) :=
  art14SecurityDomains.withExpected [.centralGovt, .macaoSarGov]
    (conclusion := "第14条涉及中央人民政府与澳门特别行政区政府两类职责主体。")

@[legal_model] def art14AuthoritiesMap : LegalModel.EnumerationMapping art14Authorities :=
  art14Authorities.mapAtoms [
    ("中央人民政府", .centralGovt),
    ("澳门特别行政区政府", .macaoSarGov)
  ]

@[legal_model, legal_organization_use] def art14AuthoritiesOrgRefs :
    OrganizationReferences art14AuthoritiesMap :=
  art14AuthoritiesMap.orgRefs fun
    | .centralGovt => some (.organization stateCouncilOrgId)
    | .macaoSarGov => none

/-- 第 14 条：防务归中央人民政府，社会治安归澳门特区政府。 -/
@[legal_model] def art14ResponsibleFor :
    LegalModel (Art14SecurityDomain → Art14ResponsibleAuthority) :=
  art14SecurityDomains.withExpected
    (fun
      | .defense => .centralGovt
      | .publicOrder => .macaoSarGov)
    (conclusion := "防务归中央人民政府，社会治安归澳门特别行政区政府。")

theorem art14_defense_and_public_order_separation (d : Art14SecurityDomain) :
    (art14ResponsibleFor.expected d = .centralGovt ↔ d = .defense) ∧
    (art14ResponsibleFor.expected d = .macaoSarGov ↔ d = .publicOrder) ∧
    art14ResponsibleFor.expected .defense ≠ art14ResponsibleFor.expected .publicOrder := by
  cases d <;> decide

/-! ## 第 15 条：中央人民政府实质任免权名单 -/

/-- 第 15 条明列由中央人民政府任免的三类澳门特区核心公职。 -/
@[legal_model, legal_non_action] inductive Art15CentralAppointedOffice where
  | chiefExecutive    -- 行政长官
  | principalOfficial -- 政府主要官员
  | procuratorGeneral -- 检察长
  deriving DecidableEq, Repr

@[legal_model] def art15CentralAppointedOffices : LegalModel (List Art15CentralAppointedOffice) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 15) "1" "中央人民政府依照本法有关规定任免澳门特别行政区行政长官、政府主要官员和检察长。")
    "第15条限定须由中央人民政府依照本法有关规定任免的三类职位：行政长官、政府主要官员和检察长。"
    "各级法官与终审法院院长由行政长官任命（终审法院院长及法官任免报全国人大常委会备案，见第87、88条），不属第15条中央直接任免范围。"
    [.chiefExecutive, .principalOfficial, .procuratorGeneral]

@[legal_model] def art15CentralAppointedOfficesMap :
    LegalModel.EnumerationMapping art15CentralAppointedOffices :=
  art15CentralAppointedOffices.mapAtoms [
    ("行政长官", .chiefExecutive),
    ("政府主要官员", .principalOfficial),
    ("检察长", .procuratorGeneral)
  ]

/-- 第 15 条中央任免程序合规核定事实。 -/
@[legal_model] structure Art15AppointmentFacts where
  office : Art15CentralAppointedOffice
  followsBasicLawProcedure : FactStatus
  decidedByCentralGovt : FactStatus
  deriving DecidableEq, Repr

/-- 第 15 条：行政长官、政府主要官员和检察长的任免须依照本法有关规定并由中央人民政府决定。 -/
@[legal_model] def art15AppointmentValid : LegalModel (Art15AppointmentFacts → FactStatus) :=
  art15CentralAppointedOffices.withExpected
    (fun f =>
      if art15CentralAppointedOffices.expected.contains f.office then
        FactStatus.and f.followsBasicLawProcedure f.decidedByCentralGovt
      else .negated)
    (conclusion := "行政长官、政府主要官员及检察长的任免必须同时满足本法前置程序（选举/协商或行政长官提名建议）与中央人民政府任免决定。")

theorem art15_requires_central_govt_decision (o : Art15CentralAppointedOffice)
    (proc central : FactStatus) :
    (art15AppointmentValid.expected ⟨o, proc, central⟩ = .established ↔
      proc = .established ∧ central = .established) ∧
    (art15AppointmentValid.expected ⟨o, proc, central⟩ = .negated ↔
      proc = .negated ∨ central = .negated) := by
  cases o <;> exact ⟨FactStatus.and_eq_established_iff proc central, and_eq_negated_iff proc central⟩

/-! ## 第 16 条：澳门特别行政区行政管理权 -/

/-- 第 16 条行政事务自行处理核定事实。 -/
@[legal_model] structure Art16AdminPowerFacts where
  isMacaoAdminAffair : FactStatus
  compliesWithBasicLaw : FactStatus
  handledByMacaoSar : FactStatus
  deriving DecidableEq, Repr

/-- 第 16 条：澳门特区享有行政管理权，依照本法有关规定自行处理澳门特区的行政事务。 -/
@[legal_model] def art16AdminManagement : LegalModel (Art16AdminPowerFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 16) "1" "澳门特别行政区享有行政管理权，依照本法有关规定自行处理澳门特别行政区的行政事务。")
    "属于澳门特区行政事务的，由澳门特区依照本法有关规定自行处理。"
    "不涵盖属中央管理的国防、外交事务。"
    (fun f => FactStatus.all [f.isMacaoAdminAffair, f.compliesWithBasicLaw, f.handledByMacaoSar])

theorem art16_admin_power_iff (f : Art16AdminPowerFacts) :
    (art16AdminManagement.expected f = .established ↔
      f.isMacaoAdminAffair = .established ∧
      f.compliesWithBasicLaw = .established ∧
      f.handledByMacaoSar = .established) ∧
    (art16AdminManagement.expected f = .negated ↔
      f.isMacaoAdminAffair = .negated ∨
      f.compliesWithBasicLaw = .negated ∨
      f.handledByMacaoSar = .negated) := by
  constructor
  · simp only [art16AdminManagement, LegalModel.literal, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [art16AdminManagement, LegalModel.literal, all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]

/-! ## 第 17 条：立法权、备案不影响生效及全国人大常委会发回审查机制 -/

/-- 第 17 条法律备案、发回与溯及力核定事实。 -/
@[legal_model] structure Art17LegislativeReviewFacts where
  enactedByMacaoLegislature : FactStatus
  filedWithNpcsc : FactStatus
  consultedBasicLawCommittee : FactStatus
  contravenesCentralOrCentralSarClauses : FactStatus
  npcscAttemptsDirectAmendment : FactStatus
  returnedByNpcsc : FactStatus
  macaoLawProvidesRetroactivity : FactStatus
  deriving DecidableEq, Repr

/-- 第 17 条评估结果：分别记录生效是否受未备案阻断、常委会发回行为是否合规、法律是否失效、以及失效是否具溯及力。 -/
@[legal_model] structure Art17ReviewOutcome where
  entryIntoForceBlockedByUnfiled : Bool
  npcscReturnActionCompliant : FactStatus
  lawImmediatelyInvalidated : FactStatus
  invalidationHasRetroactiveEffect : FactStatus
  deriving DecidableEq, Repr

/-- 第 17 条：备案不影响生效；常委会发回须先征询澳门基本法委员会、仅针对中央管理事务或中央与澳门关系条款且不得修改；
经合规发回的法律立即失效，且除澳门特区法律另有规定外无溯及力。 -/
@[legal_model] def art17LegislativeReview :
    LegalModel (Art17LegislativeReviewFacts → Art17ReviewOutcome) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 17) "3" "全国人民代表大会常务委员会在征询其所属的澳门特别行政区基本法委员会的意见后，如认为澳门特别行政区立法机关制定的任何法律不符合本法关于中央管理的事务及中央和澳门特别行政区关系的条款，可将有关法律发回，但不作修改。经全国人民代表大会常务委员会发回的法律立即失效。该法律的失效，除澳门特别行政区的法律另有规定外，无溯及力。")
    "第17条确立四重规则：（1）报全国人大常委会备案不影响该法律生效；（2）常委会发回须先征询基本法委员会且限于中央事务或中央与澳门关系条款，且严禁修改原文；（3）发回即立即失效；（4）失效原则上无溯及力，除非澳门特区法律另有规定。"
    "对仅涉澳门自治范围条款的本地法律，第17条第3款不赋予常委会发回权；本模型区分是否具备发回事由与程序要件，不替代常委会审查判断。"
    (fun f =>
      let returnCompliant := FactStatus.all [
        f.enactedByMacaoLegislature,
        f.consultedBasicLawCommittee,
        f.contravenesCentralOrCentralSarClauses,
        FactStatus.not f.npcscAttemptsDirectAmendment
      ]
      let invalidated := FactStatus.and f.returnedByNpcsc returnCompliant
      let retroactive := whenStatus invalidated f.macaoLawProvidesRetroactivity .negated
      { entryIntoForceBlockedByUnfiled := false
        npcscReturnActionCompliant := returnCompliant
        lawImmediatelyInvalidated := invalidated
        invalidationHasRetroactiveEffect := retroactive })
    (methods := [.literal, .systematic])
    (supporting := [
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 17) "1" "澳门特别行政区享有立法权。") "第17条第1款确立澳门特区立法权。",
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 17) "2" "澳门特别行政区的立法机关制定的法律须报全国人民代表大会常务委员会备案。备案不影响该法律的生效。")
        "第17条第2款确立备案义务且备案不影响法律生效。"
    ])

theorem art17_filing_never_blocks_entry_into_force (f : Art17LegislativeReviewFacts) :
    (art17LegislativeReview.expected f).entryIntoForceBlockedByUnfiled = false := by
  rfl

theorem art17_direct_amendment_forbidden_and_non_retroactive_default
    (e fi c cont ret : FactStatus) :
    (art17LegislativeReview.expected ⟨e, fi, c, cont, .established, ret, .negated⟩).npcscReturnActionCompliant = .negated ∧
    (art17LegislativeReview.expected ⟨.established, fi, .established, .established, .negated, .established, .negated⟩).lawImmediatelyInvalidated = .established ∧
    (art17LegislativeReview.expected ⟨.established, fi, .established, .established, .negated, .established, .negated⟩).invalidationHasRetroactiveEffect = .negated := by
  cases e <;> cases fi <;> cases c <;> cases cont <;> cases ret <;> decide

/-- 第 17 条全输出字段全称刻画与三态未决传播定理（锁定全部四项输出，防止任一要件或分支退化）。 -/
theorem art17_full_outcome_universal (f : Art17LegislativeReviewFacts) :
    let out := art17LegislativeReview.expected f
    let rc := FactStatus.all [f.enactedByMacaoLegislature, f.consultedBasicLawCommittee,
      f.contravenesCentralOrCentralSarClauses, FactStatus.not f.npcscAttemptsDirectAmendment]
    out.entryIntoForceBlockedByUnfiled = false ∧
    out.npcscReturnActionCompliant = rc ∧
    out.lawImmediatelyInvalidated = FactStatus.and f.returnedByNpcsc rc ∧
    out.invalidationHasRetroactiveEffect =
      whenStatus (FactStatus.and f.returnedByNpcsc rc) f.macaoLawProvidesRetroactivity .negated ∧
    (art17LegislativeReview.expected
      ⟨.established, f.filedWithNpcsc, .undetermined, .established, .negated, .established, f.macaoLawProvidesRetroactivity⟩).lawImmediatelyInvalidated = .undetermined := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## 第 18 条：澳门实行的法律体系、附件三增减与紧急状态适用全国性法律 -/

/-- 第 18 条第 1 款明列在澳门特别行政区实行的三类法律渊源，加上第 2、4 款例外适用的全国性法律。 -/
@[legal_model, legal_non_action] inductive Art18LawCategory where
  | basicLaw               -- 本法
  | art8PreExistingLaws    -- 本法第八条规定的澳门原有法律
  | macaoLegislatureLaws   -- 澳门特别行政区立法机关制定的法律
  | annexIIINationalLaw    -- 列于本法附件三的法律
  | emergencyNationalLaw   -- 战争状态或紧急状态命令实施的有关全国性法律
  deriving DecidableEq, Repr

@[legal_model] def art18LawCategories : LegalModel (List Art18LawCategory) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 18) "1" "在澳门特别行政区实行的法律为本法以及本法第八条规定的澳门原有法律和澳门特别行政区立法机关制定的法律。")
    "第18条确立在澳门特区实行的法律体系：本法、第8条原有法律、特区立法机关制定的法律，以及经附件三在当地公布/立法实施或战时紧急状态命令实施的全国性法律。"
    "全国性法律原则上不在澳门特区实施，仅附件三渠道与战争/紧急状态渠道构成明文例外。"
    [.basicLaw, .art8PreExistingLaws, .macaoLegislatureLaws, .annexIIINationalLaw, .emergencyNationalLaw]
    (methods := [.literal, .systematic])
    (supporting := [
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 18) "2" "全国性法律除列于本法附件三者外，不在澳门特别行政区实施。凡列于本法附件三的法律，由澳门特别行政区在当地公布或立法实施。")
        "第18条第2款明定附件三全国性法律例外及当地公布或立法实施机制。",
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 18) "3" "全国人民代表大会常务委员会在征询其所属的澳门特别行政区基本法委员会和澳门特别行政区政府的意见后，可对列于本法附件三的法律作出增减。列入附件三的法律应限于有关国防、外交和其他依照本法规定不属于澳门特别行政区自治范围的法律。")
        "第18条第3款规定附件三增减的双征询程序与非自治范围实体边界。",
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 18) "4" "在全国人民代表大会常务委员会决定宣布战争状态或因澳门特别行政区内发生澳门特别行政区政府不能控制的危及国家统一或安全的动乱而决定澳门特别行政区进入紧急状态时，中央人民政府可发布命令将有关全国性法律在澳门特别行政区实施。")
        "第18条第4款规定战争状态或紧急状态下中央人民政府命令实施全国性法律的条件。"
    ])

@[legal_model] def art18LawCategoriesMap : LegalModel.EnumerationMapping art18LawCategories :=
  art18LawCategories.mapAtoms [
    ("本法", .basicLaw),
    ("本法第八条规定的澳门原有法律", .art8PreExistingLaws),
    ("澳门特别行政区立法机关制定的法律", .macaoLegislatureLaws),
    ("列于本法附件三的法律", .annexIIINationalLaw),
    ("将有关全国性法律在澳门特别行政区实施", .emergencyNationalLaw)
  ]

/-- 第 18 条第 2–4 款全国性法律在澳门适用及附件三增减核定事实。 -/
@[legal_model] structure Art18NationalLawFacts where
  listedInAnnexIII : FactStatus
  promulgatedOrLegislatedLocally : FactStatus
  consultedBasicLawCommittee : FactStatus
  consultedMacaoGov : FactStatus
  outsideMacaoAutonomyScope : FactStatus
  npcscDeclaredWarState : FactStatus
  npcscDeclaredMacaoEmergencyDueToUncontrollableTurmoil : FactStatus
  centralGovIssuedOrder : FactStatus
  deriving DecidableEq, Repr

/-- 第 18 条：分别判定（1）普通全国性法律是否依法在澳适用（附件三+当地公布/立法，或战争/紧急状态+中央人民政府命令），
以及（2）将其增列进附件三是否符合第 3 款双征询与范围限制。 -/
@[legal_model] def art18NationalLawApplicability :
    LegalModel (Art18NationalLawFacts → FactStatus × FactStatus) :=
  art18LawCategories.withExpected
    (fun f =>
      let viaAnnexIII := FactStatus.and f.listedInAnnexIII f.promulgatedOrLegislatedLocally
      let emergencyTrigger :=
        FactStatus.or f.npcscDeclaredWarState f.npcscDeclaredMacaoEmergencyDueToUncontrollableTurmoil
      let viaEmergency := FactStatus.and emergencyTrigger f.centralGovIssuedOrder
      let applicable := FactStatus.or viaAnnexIII viaEmergency
      let annexAddEligible := FactStatus.all [
        f.consultedBasicLawCommittee,
        f.consultedMacaoGov,
        f.outsideMacaoAutonomyScope
      ]
      (applicable, annexAddEligible))
    (conclusion := "全国性法律仅能经附件三并由澳门特区当地公布或立法实施，或在全国人大常委会决定战争状态或澳门紧急状态后由中央人民政府发布命令在澳实施；增减附件三须双征询并限于国防、外交及其他不属于特区自治范围的法律。")

theorem art18_non_annex_non_emergency_national_law_inapplicable
    (p blc gov out ord : FactStatus) :
    (art18NationalLawApplicability.expected
      ⟨.negated, p, blc, gov, out, .negated, .negated, ord⟩).1 = .negated := by
  cases p <;> cases blc <;> cases gov <;> cases out <;> cases ord <;> decide

theorem art18_annex_addition_requires_dual_consultation_and_non_autonomy
    (f : Art18NationalLawFacts) :
    ((art18NationalLawApplicability.expected f).2 = .established ↔
      f.consultedBasicLawCommittee = .established ∧
      f.consultedMacaoGov = .established ∧
      f.outsideMacaoAutonomyScope = .established) ∧
    ((art18NationalLawApplicability.expected f).2 = .negated ↔
      f.consultedBasicLawCommittee = .negated ∨
      f.consultedMacaoGov = .negated ∨
      f.outsideMacaoAutonomyScope = .negated) := by
  constructor
  · simp only [art18NationalLawApplicability, LegalModel.withExpected, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [art18NationalLawApplicability, LegalModel.withExpected, all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]

/-- 第 18 条双输出全称刻画与三态未决传播定理（锁定全国性法律适用与附件三增减双组件）。 -/
theorem art18_full_tuple_universal (f : Art18NationalLawFacts) :
    let out := art18NationalLawApplicability.expected f
    out.1 = FactStatus.or
      (FactStatus.and f.listedInAnnexIII f.promulgatedOrLegislatedLocally)
      (FactStatus.and (FactStatus.or f.npcscDeclaredWarState f.npcscDeclaredMacaoEmergencyDueToUncontrollableTurmoil)
        f.centralGovIssuedOrder) ∧
    out.2 = FactStatus.all [f.consultedBasicLawCommittee, f.consultedMacaoGov, f.outsideMacaoAutonomyScope] ∧
    (art18NationalLawApplicability.expected
      ⟨.undetermined, .established, .undetermined, .established, .established, .negated, .negated, .negated⟩) =
      (.undetermined, .undetermined) := by
  refine ⟨rfl, rfl, rfl⟩

/-! ## 第 19 条：独立司法权、国家行为豁免与行政长官证明文件链条 -/

/-- 第 19 条法院管辖权与国家行为事实证明核定事实。
注意时间先后契约：`centralCertificateObtainedBeforeCeIssue` 专门核验“行政长官在发出证明文件**前**，
须取得中央人民政府的证明书”之法定先后顺序，防止“先发行政长官证明文件、事后补领中央证明书”与依法事先取得混同。 -/
@[legal_model] structure Art19JudicialFacts where
  withinMacaoCase : FactStatus
  excludedByPreExistingLimits : FactStatus
  isActOfStateDefenseOrForeign : FactStatus
  hasFactualQuestionOnActOfState : FactStatus
  ceObtainedCentralCertificate : FactStatus
  centralCertificateObtainedBeforeCeIssue : FactStatus
  courtObtainedCeCertificate : FactStatus
  deriving DecidableEq, Repr

/-- 第 19 条评估结果：法院是否享有审判管辖权，以及国家行为事实证明文件是否有效且具约束力。 -/
@[legal_model] structure Art19JudicialOutcome where
  courtHasJurisdiction : FactStatus
  bindingCeCertificateValid : FactStatus
  deriving DecidableEq, Repr

/-- 第 19 条：除原有法律制度和原则限制以及国防、外交等国家行为外，澳门法院对特区所有案件均有审判权；
审理中遇有国家行为事实问题，须取得行政长官证明文件，而行政长官发出前须事先取得中央人民政府证明书。 -/
@[legal_model] def art19JudicialJurisdiction :
    LegalModel (Art19JudicialFacts → Art19JudicialOutcome) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 19) "3" "澳门特别行政区法院对国防、外交等国家行为无管辖权。澳门特别行政区法院在审理案件中遇有涉及国防、外交等国家行为的事实问题，应取得行政长官就该等问题发出的证明文件，上述文件对法院有约束力。行政长官在发出证明文件前，须取得中央人民政府的证明书。")
    "澳门特区法院享有独立司法权和终审权，但受原有法律制度原则限制并对国防、外交等国家行为无管辖权；涉及国家行为事实问题时，须走“事先取得中央人民政府证明书 -> 行政长官发出证明文件 -> 法院取得并受约束”的严格先后两级证明链条。"
    "第19条第3款亦构成第89条第1款法官不听从任何命令指示原则的唯一明文例外；先发后补（centralCertificateObtainedBeforeCeIssue = .negated）不满足“发出证明文件前”的法定前置时序。"
    (fun f =>
      let excluded := FactStatus.or f.excludedByPreExistingLimits f.isActOfStateDefenseOrForeign
      let hasJuris := unlessException f.withinMacaoCase excluded
      let certValid := whenStatus f.hasFactualQuestionOnActOfState
        (FactStatus.all [
          f.ceObtainedCentralCertificate,
          f.centralCertificateObtainedBeforeCeIssue,
          f.courtObtainedCeCertificate
        ])
        .undetermined
      { courtHasJurisdiction := hasJuris
        bindingCeCertificateValid := certValid })
    (methods := [.literal, .systematic])
    (supporting := [
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 19) "1" "澳门特别行政区享有独立的司法权和终审权。") "第19条第1款确立独立司法权和终审权。",
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 19) "2" "澳门特别行政区法院除继续保持澳门原有法律制度和原则对法院审判权所作的限制外，对澳门特别行政区所有的案件均有审判权。")
        "第19条第2款明定原有审判权限制。"
    ])

theorem art19_act_of_state_bars_jurisdiction_and_cert_requires_central_certificate
    (w lim fq ce prior c : FactStatus) :
    (art19JudicialJurisdiction.expected ⟨w, lim, .established, fq, ce, prior, c⟩).courtHasJurisdiction = .negated ∧
    ((art19JudicialJurisdiction.expected ⟨w, lim, .negated, .established, ce, prior, c⟩).bindingCeCertificateValid = .established ↔
      ce = .established ∧ prior = .established ∧ c = .established) ∧
    ((art19JudicialJurisdiction.expected ⟨w, lim, .negated, .established, ce, prior, c⟩).bindingCeCertificateValid = .negated ↔
      ce = .negated ∨ prior = .negated ∨ c = .negated) ∧
    (art19JudicialJurisdiction.expected ⟨.established, .negated, .negated, .established, .established, .negated, .established⟩).bindingCeCertificateValid = .negated := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · cases w <;> cases lim <;>
      simp [art19JudicialJurisdiction, LegalModel.literal, unlessException,
        FactStatus.and, FactStatus.or, FactStatus.not]
  · simp only [art19JudicialJurisdiction, LegalModel.literal, whenStatus, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [art19JudicialJurisdiction, LegalModel.literal, whenStatus, all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]

/-- 第 19 条双输出全称刻画与三态未决传播定理（锁定管辖权与国家行为先后证明链双组件）。 -/
theorem art19_full_outcome_universal (f : Art19JudicialFacts) :
    let out := art19JudicialJurisdiction.expected f
    out.courtHasJurisdiction =
      unlessException f.withinMacaoCase (FactStatus.or f.excludedByPreExistingLimits f.isActOfStateDefenseOrForeign) ∧
    out.bindingCeCertificateValid =
      whenStatus f.hasFactualQuestionOnActOfState
        (FactStatus.all [f.ceObtainedCentralCertificate, f.centralCertificateObtainedBeforeCeIssue,
          f.courtObtainedCeCertificate]) .undetermined ∧
    (art19JudicialJurisdiction.expected
      ⟨.established, .negated, .undetermined, .undetermined,
       f.ceObtainedCentralCertificate, f.centralCertificateObtainedBeforeCeIssue, f.courtObtainedCeCertificate⟩) =
      ⟨.undetermined, .undetermined⟩ := by
  refine ⟨rfl, rfl, rfl⟩

/-! ## 第 20 条：中央授予的其他权力 -/

/-- 第 20 条明列可向澳门特区授予其他权力的三类中央机关。 -/
@[legal_model, legal_non_action] inductive Art20GrantingOrgan where
  | npc          -- 全国人民代表大会
  | npcsc        -- 全国人民代表大会常务委员会
  | centralGovt  -- 中央人民政府
  deriving DecidableEq, Repr

@[legal_model] def art20GrantingOrgans : LegalModel (List Art20GrantingOrgan) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 20) "1" "澳门特别行政区可享有全国人民代表大会、全国人民代表大会常务委员会或中央人民政府授予的其他权力。")
    "第20条将额外授权主体限定为全国人民代表大会、全国人民代表大会常务委员会或中央人民政府三类中央机关。"
    "须有明示授权依据，不能推定地方或中央各部门具备第20条授权主体资格。"
    [.npc, .npcsc, .centralGovt]

@[legal_model] def art20GrantingOrgansMap : LegalModel.EnumerationMapping art20GrantingOrgans :=
  art20GrantingOrgans.mapAtoms [
    ("全国人民代表大会", .npc),
    ("全国人民代表大会常务委员会", .npcsc),
    ("中央人民政府", .centralGovt)
  ]

@[legal_model, legal_organization_use] def art20GrantingOrgansOrgRefs :
    OrganizationReferences art20GrantingOrgansMap :=
  art20GrantingOrgansMap.orgRefs fun
    | .npc => some (.organization npcOrgId)
    | .npcsc => some (.organization npcscOrgId)
    | .centralGovt => some (.organization stateCouncilOrgId)

/-- 第 20 条额外授权有效性核定。 -/
@[legal_model] structure Art20GrantFacts where
  grantor : Art20GrantingOrgan
  explicitGrantMade : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art20AdditionalPowerValid : LegalModel (Art20GrantFacts → FactStatus) :=
  art20GrantingOrgans.withExpected
    (fun f =>
      if art20GrantingOrgans.expected.contains f.grantor then f.explicitGrantMade else .negated)
    (conclusion := "经全国人大、全国人大常委会或中央人民政府明示授予的其他权力，澳门特区方可享有。")

theorem art20_grant_valid_iff (g : Art20GrantingOrgan) (m : FactStatus) :
    art20AdditionalPowerValid.expected ⟨g, m⟩ = m := by
  cases g <;> rfl

/-! ## 第 21 条：澳门中国公民参与国家事务管理与选出全国人大代表 -/

/-- 第 21 条参与国家事务管理及选举澳门全国人大代表的资格核定事实。 -/
@[legal_model] structure Art21StateParticipationFacts where
  isMacaoResident : FactStatus
  isChineseCitizen : FactStatus
  followsNpcQuotaAndMethod : FactStatus
  electedInMacao : FactStatus
  deriving DecidableEq, Repr

/-- 第 21 条：澳门居民中的中国公民依法参与国家事务管理，并在澳门按全国人大确定名额和办法选出澳门全国人大代表。 -/
@[legal_model] def art21NpcDeputyElection : LegalModel (Art21StateParticipationFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 21) "2" "根据全国人民代表大会确定的代表名额和代表产生办法，由澳门特别行政区居民中的中国公民在澳门选出澳门特别行政区的全国人民代表大会代表，参加最高国家权力机关的工作。")
    "参加澳门全国人大代表选举须同时满足澳门居民身份、中国公民身份、在澳门选出以及符合全国人大确定的代表名额和产生办法。"
    "非中国籍澳门居民不具备本条选出或担任全国人大代表的法定身份要件。"
    (fun f => FactStatus.all [
      f.isMacaoResident, f.isChineseCitizen, f.followsNpcQuotaAndMethod, f.electedInMacao
    ])
    (methods := [.literal, .systematic])
    (supporting := [
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 21) "1" "澳门特别行政区居民中的中国公民依法参与国家事务的管理。")
        "第21条第1款确立澳门居民中中国公民依法参与国家事务管理的原则。"
    ])

theorem art21_non_chinese_citizen_ineligible (r q e : FactStatus) :
    art21NpcDeputyElection.expected ⟨r, .negated, q, e⟩ = .negated := by
  cases r <;> cases q <;> cases e <;> decide

theorem art21_election_requirements_iff (f : Art21StateParticipationFacts) :
    (art21NpcDeputyElection.expected f = .established ↔
      f.isMacaoResident = .established ∧ f.isChineseCitizen = .established ∧
      f.followsNpcQuotaAndMethod = .established ∧ f.electedInMacao = .established) ∧
    (art21NpcDeputyElection.expected f = .negated ↔
      f.isMacaoResident = .negated ∨ f.isChineseCitizen = .negated ∨
      f.followsNpcQuotaAndMethod = .negated ∨ f.electedInMacao = .negated) := by
  constructor
  · simp only [art21NpcDeputyElection, LegalModel.literal, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [art21NpcDeputyElection, LegalModel.literal, all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]

/-! ## 第 22 条：不干预原则、内地驻澳机构双批与守法、内地入澳批准 -/

/-- 第 22 条第 1–4 款规范的中央部门及省级单位互动核定事实。 -/
@[legal_model] structure Art22MainlandRelationsFacts where
  interferesInMacaoAutonomy : FactStatus
  macaoGovConsentedToOffice : FactStatus
  centralGovApprovedOffice : FactStatus
  officeAndStaffObeyMacaoLaw : FactStatus
  mainlandEntrantHasApproval : FactStatus
  settlementQuotaConsultedMacaoGov : FactStatus
  deriving DecidableEq, Repr

/-- 第 22 条评估结果：分列不干预合规、在澳设机构及守法合规、以及内地人员入澳与定居配额程序合规。 -/
@[legal_model] structure Art22ComplianceOutcome where
  nonInterferenceCompliant : FactStatus
  officeEstablishmentAndLawCompliant : FactStatus
  entryAndSettlementCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第 22 条：严禁干预自治事务；在澳设立机构须征得特区政府同意并经中央人民政府批准且遵守澳门法律；
内地人员入澳须办批准手续，定居人数由中央主管部门征求特区政府意见后确定。 -/
@[legal_model] def art22MainlandRelations :
    LegalModel (Art22MainlandRelationsFacts → Art22ComplianceOutcome) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 22) "2" "中央各部门、各省、自治区、直辖市如需在澳门特别行政区设立机构，须征得澳门特别行政区政府同意并经中央人民政府批准。")
    "第22条确立四重制度屏障：不得干预特区自治事务；在澳设机构须经特区政府同意+中央人民政府批准双门槛；一切驻澳机构及人员须遵守澳门法律；内地人员入澳须经批准且定居人数须征求特区政府意见。"
    "第22条第5款另授权澳门特区可在北京设立办事机构。"
    (fun f =>
      { nonInterferenceCompliant := FactStatus.not f.interferesInMacaoAutonomy
        officeEstablishmentAndLawCompliant := FactStatus.all [
          f.macaoGovConsentedToOffice,
          f.centralGovApprovedOffice,
          f.officeAndStaffObeyMacaoLaw
        ]
        entryAndSettlementCompliant := FactStatus.and
          f.mainlandEntrantHasApproval f.settlementQuotaConsultedMacaoGov })
    (methods := [.literal, .systematic])
    (supporting := [
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 22) "1" "中央人民政府所属各部门、各省、自治区、直辖市均不得干预澳门特别行政区依照本法自行管理的事务。")
        "第22条第1款确立不干预原则。",
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 22) "3" "中央各部门、各省、自治区、直辖市在澳门特别行政区设立的一切机构及其人员均须遵守澳门特别行政区的法律。")
        "第22条第3款规定驻澳机构及其人员守法义务。",
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 22) "4" "各省、自治区、直辖市的人进入澳门特别行政区须办理批准手续，其中进入澳门特别行政区定居的人数由中央人民政府主管部门征求澳门特别行政区政府的意见后确定。")
        "第22条第4款规定入澳批准手续与定居人数征求意见程序。",
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 22) "5" "澳门特别行政区可在北京设立办事机构。")
        "第22条第5款授权特区在京设办事机构。"
    ])

theorem art22_office_requires_dual_consent_and_macao_law (f : Art22MainlandRelationsFacts) :
    ((art22MainlandRelations.expected f).officeEstablishmentAndLawCompliant = .established ↔
      f.macaoGovConsentedToOffice = .established ∧
      f.centralGovApprovedOffice = .established ∧
      f.officeAndStaffObeyMacaoLaw = .established) ∧
    ((art22MainlandRelations.expected f).officeEstablishmentAndLawCompliant = .negated ↔
      f.macaoGovConsentedToOffice = .negated ∨
      f.centralGovApprovedOffice = .negated ∨
      f.officeAndStaffObeyMacaoLaw = .negated) := by
  constructor
  · simp only [art22MainlandRelations, LegalModel.literal, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [art22MainlandRelations, LegalModel.literal, all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]

theorem art22_interference_is_non_compliant (f : Art22MainlandRelationsFacts)
    (h : f.interferesInMacaoAutonomy = .established) :
    (art22MainlandRelations.expected f).nonInterferenceCompliant = .negated := by
  simp [art22MainlandRelations, LegalModel.literal, h, FactStatus.not]

/-- 第 22 条三输出全称刻画与三态未决传播定理（锁定不干预、驻澳机构双批守法与入澳定居三项输出）。 -/
theorem art22_full_outcome_universal (f : Art22MainlandRelationsFacts) :
    let out := art22MainlandRelations.expected f
    out.nonInterferenceCompliant = FactStatus.not f.interferesInMacaoAutonomy ∧
    out.officeEstablishmentAndLawCompliant =
      FactStatus.all [f.macaoGovConsentedToOffice, f.centralGovApprovedOffice, f.officeAndStaffObeyMacaoLaw] ∧
    out.entryAndSettlementCompliant =
      FactStatus.and f.mainlandEntrantHasApproval f.settlementQuotaConsultedMacaoGov ∧
    (art22MainlandRelations.expected ⟨.undetermined, .established, .undetermined, .established, .established, .undetermined⟩) =
      ⟨.undetermined, .undetermined, .undetermined⟩ := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-! ## 第 23 条：澳门特区自行立法维护国家安全七项禁止范围 -/

/-- 第 23 条明列须由澳门特区自行立法禁止的七类行为。 -/
@[legal_model, legal_non_action] inductive Art23ProhibitedConduct where
  | treason                   -- 叛国
  | secession                 -- 分裂国家
  | sedition                  -- 煽动叛乱
  | subversionAgainstCentral  -- 颠覆中央人民政府
  | theftOfStateSecrets       -- 窃取国家机密
  | foreignPoliticalActivity  -- 外国的政治性组织或团体在澳门特别行政区进行政治活动
  | localForeignPoliticalTies -- 澳门特别行政区的政治性组织或团体与外国的政治性组织或团体建立联系
  deriving DecidableEq, Repr

@[legal_model] def art23ProhibitedConducts : LegalModel (List Art23ProhibitedConduct) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 23) "1" "澳门特别行政区应自行立法禁止任何叛国、分裂国家、煽动叛乱、颠覆中央人民政府及窃取国家机密的行为，禁止外国的政治性组织或团体在澳门特别行政区进行政治活动，禁止澳门特别行政区的政治性组织或团体与外国的政治性组织或团体建立联系。")
    "第23条规定澳门特别行政区负有自行立法义务，全面覆盖五类危害国家安全犯罪行为及两类涉外国政治性组织活动与联系禁令，共七项法定范围。"
    "本模型核对特区维护国家安全本地立法是否覆盖全部七项法定禁止内容，不替代具体罪名构成要件审理。"
    [.treason, .secession, .sedition, .subversionAgainstCentral,
     .theftOfStateSecrets, .foreignPoliticalActivity, .localForeignPoliticalTies]

@[legal_model] def art23ProhibitedConductsMap :
    LegalModel.EnumerationMapping art23ProhibitedConducts :=
  art23ProhibitedConducts.mapAtoms [
    ("叛国", .treason),
    ("分裂国家", .secession),
    ("煽动叛乱", .sedition),
    ("颠覆中央人民政府", .subversionAgainstCentral),
    ("窃取国家机密", .theftOfStateSecrets),
    ("外国的政治性组织或团体在澳门特别行政区进行政治活动", .foreignPoliticalActivity),
    ("澳门特别行政区的政治性组织或团体与外国的政治性组织或团体建立联系", .localForeignPoliticalTies)
  ]

/-- 第 23 条：校验本地立法对七项禁止行为的覆全状态。 -/
@[legal_model] def art23LegislationComplete :
    LegalModel ((Art23ProhibitedConduct → FactStatus) → FactStatus) :=
  art23ProhibitedConducts.withExpected
    (fun covered => FactStatus.all (art23ProhibitedConducts.expected.map covered))
    (conclusion := "澳门特区自行立法履行第23条义务，须逐项覆盖全部七类法定禁止行为，缺任一项均未完整履行。")

theorem art23_complete_iff (covered : Art23ProhibitedConduct → FactStatus) :
    (art23LegislationComplete.expected covered = .established ↔
      ∀ c : Art23ProhibitedConduct, covered c = .established) ∧
    (art23LegislationComplete.expected covered = .negated ↔
      ∃ c : Art23ProhibitedConduct, covered c = .negated) := by
  constructor
  · change FactStatus.all (art23ProhibitedConducts.expected.map covered) = .established ↔ _
    rw [FactStatus.all_eq_established_iff]
    constructor
    · intro h c
      apply h
      exact List.mem_map.mpr ⟨c, by cases c <;> decide, rfl⟩
    · intro h x hx
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
      exact h c
  · change FactStatus.all (art23ProhibitedConducts.expected.map covered) = .negated ↔ _
    rw [all_eq_negated_iff]
    constructor
    · rintro ⟨_, hx, rfl⟩
      obtain ⟨c, _, hEq⟩ := List.mem_map.mp hx
      exact ⟨c, hEq⟩
    · rintro ⟨c, hc⟩
      exact ⟨covered c, List.mem_map.mpr ⟨c, by cases c <;> decide, rfl⟩, hc⟩

end CnLaw.Semantics.Constitutional.MacaoBasicLaw.CentralSarRelations
