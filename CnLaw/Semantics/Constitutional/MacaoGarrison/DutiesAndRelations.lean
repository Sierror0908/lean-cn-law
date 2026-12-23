import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Constitution.StateInstitutions.IndependentPowers

/-!
# 《中华人民共和国澳门特别行政区驻军法》总则、防务职责、特区关系、义务纪律与附则（第 1–19、28–30 条）

- **正式法名**：《中华人民共和国澳门特别行政区驻军法》（全国目录编号 `cn_02_034`）。
- **版本与施行**：1999 年 6 月 28 日第九届全国人民代表大会常务委员会第十次会议通过，同日公布，依第 30 条自 `1999-12-20` 起施行。
- **已建模条款**：第 1–19 条、第 28–30 条（与既有模块
  `CnLaw.Semantics.Constitutional.MacaoGarrison.Jurisdiction` 的第 20–27 条合并构成全法 30/30 条号登记）。
- **阅读导航**：
  1. 总则（第 1–5 条）：立法宗旨与双法依据、中央军委领导/按防务需要确定部队组成与员额/人员轮换、不干预地方事务与特区请求协助原则、遵守全国性法律与澳门特区法律双重合规、中央人民政府负担驻军费用；
  2. 防务职责（第 6–9 条）：四项明列防务职责、战争/紧急状态依全国性法律履职、装备物资与持证履职人员车辆执法豁免（第 8 条两款）、依法制止妨碍执行职务行为；
  3. 驻军与特区政府关系（第 10–15 条）：支持保障/立法保障/涉驻军政策法案及行政法规三类载体征求意见、涉及公共利益军事活动事先通报、军事设施保护与禁区五款规则（含禁止任何组织个人破坏危害设施）、军事用地无偿提供/退出无偿移交/公共用途换地费用对比、协助维持社会治安和救助灾害三级批准指挥链及“与执行任务相适应”之执法权力限定、必要联系协商；
  4. 驻军人员义务与纪律（第 16–19 条）：五项明列义务、禁止参加澳门三类本地组织、营利活动与军人职责不相称活动的非对称禁令、违法法律责任与违纪纪律处分双轨追究；
  5. 附则（第 28–30 条）：军事司法机关与澳门特区司法机关及执法机关协商联系协助、全国人大常委会专属解释权、1999 年 12 月 20 日精确公历施行边界。
- **共用计算口径与模型边界**：
  - 所有事实输入采用三值 `CnLaw.Organization.FactStatus`；施行日期采用 `CnLaw.TimePeriod.Ymd`（非法公历日 fail-closed 返回 `none`）；
  - 本模块限定作用域于《澳门特别行政区驻军法》（`cn_02_034`），严格忠实于其相较《香港特别行政区驻军法》（`cn_02_030`）在部队组成（第 2 条）、草拟行政法规征求意见（第 10 条第 3 款）、军事用地无偿提供（第 13 条第 1 款）及任务相适应执法权力（第 14 条第 3 款）上的规范差异。
-/

namespace CnLaw.Semantics.Constitutional.MacaoGarrison.DutiesAndRelations

open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.LegalModel CnLaw.TimePeriod

/-! ## 第一章：总则（第 1–5 条） -/

/-- 第 1 条明列的立法双法依据。 -/
@[legal_model, legal_non_action] inductive MacaoStatutoryBasis where
  | constitution
  | macaoBasicLaw
  deriving DecidableEq, Repr

@[legal_model] def art1BasisListModel : LegalModel (List MacaoStatutoryBasis) :=
  (SourceText.mk ⟨.registered "cn_02_034", "1999-12-20", .ordinary 1, "1"⟩
    "为了保障中央人民政府派驻澳门特别行政区负责防务的军队依法履行职责，维护国家的主权、统一、领土完整和澳门的安全，根据宪法和澳门特别行政区基本法，制定本法。").literalModel
    "第 1 条明确本法根据宪法和澳门特别行政区基本法制定，以保障澳门驻军依法履行职责并维护国家主权、统一、领土完整和澳门安全。"
    "仅刻画立法依据与宗旨结构，不替代澳门基本法第 14 条等实体规范审查。"
    [.constitution, .macaoBasicLaw]

@[legal_model] def art1BasisListMapping : EnumerationMapping art1BasisListModel :=
  art1BasisListModel.mapAtoms [("宪法", .constitution), ("澳门特别行政区基本法", .macaoBasicLaw)]

@[legal_model] def art1PurposeSatisfied (constitutionGrounded basicLawGrounded defensePurpose : FactStatus) :
    FactStatus :=
  FactStatus.all [constitutionGrounded, basicLawGrounded, defensePurpose]

@[legal_model] def art1PurposeBinding : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  art1BasisListModel.withExpected art1PurposeSatisfied
    "第 1 条要求同时满足宪法依据、澳门特别行政区基本法依据与防务安全立法目的。"
    "仅用于条文宗旨核验。"

@[legal_auxiliary "纯三值强 Kleene 逻辑 FactStatus.all 否定充要辅助引理"]
private theorem factStatus_all_eq_negated_iff : ∀ (xs : List FactStatus),
    FactStatus.all xs = .negated ↔ ∃ x ∈ xs, x = .negated
  | [] => by simp [FactStatus.all]
  | x :: xs => by
    have ih := factStatus_all_eq_negated_iff xs
    cases x <;> cases h : FactStatus.all xs <;> simp [FactStatus.all, FactStatus.and, h]
    all_goals first
      | exact fun hm => by have := ih.mpr ⟨.negated, hm, rfl⟩; simp [h] at this
      | exact by obtain ⟨y, hy, rfl⟩ := ih.mp h; exact hy

theorem art1_purpose_satisfied_iff (c b d : FactStatus) :
    (art1PurposeSatisfied c b d = .established ↔
      c = .established ∧ b = .established ∧ d = .established) ∧
    (art1PurposeSatisfied c b d = .negated ↔
      c = .negated ∨ b = .negated ∨ d = .negated) := by
  cases c <;> cases b <;> cases d <;> decide

/-- 第 2 条：中国人民解放军驻澳门部队的中央军委领导、按防务需要确定部队组成与员额、人员轮换制度。 -/
@[legal_model] structure Art2StructureFacts where
  dispatchedByCpgForMacaoDefense : FactStatus
  ledByCmc : FactStatus
  compositionAndSizeSetByMacaoDefenseNeeds : FactStatus
  implementsRotationSystem : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art2StructureCompliant (f : Art2StructureFacts) : FactStatus :=
  FactStatus.all
    [f.dispatchedByCpgForMacaoDefense, f.ledByCmc,
     f.compositionAndSizeSetByMacaoDefenseNeeds, f.implementsRotationSystem]

@[legal_model] def art2Binding : LegalModel (Art2StructureFacts → FactStatus) :=
  (SourceText.mk ⟨.registered "cn_02_034", "1999-12-20", .ordinary 2, "2"⟩
    "澳门驻军由中华人民共和国中央军事委员会领导，其部队组成、员额根据澳门特别行政区防务的需要确定。").literalModel
    "澳门驻军由中央人民政府派驻负责澳门防务、受中央军委领导，其部队组成与员额均依澳门特区防务需要确定（区别于香港驻军法第 2 条明定陆海空三军），并实行人员轮换制度。"
    "具体部队编成、员额与轮换安排须由外部防务决定核定。"
    art2StructureCompliant
    (methods := [.literal, .systematic])
    (supporting :=
      [⟨SourceText.mk ⟨.registered "cn_02_034", "1999-12-20", .ordinary 2, "1"⟩ "中央人民政府派驻澳门特别行政区负责防务的军队，称中国人民解放军驻澳门部队（以下称澳门驻军）。",
        .relatedProvision, "第 2 条第 1 款正式名称与中央人民政府派驻防务定位。"⟩,
       ⟨SourceText.mk ⟨.registered "cn_02_034", "1999-12-20", .ordinary 2, "3"⟩ "澳门驻军实行人员轮换制度。",
        .relatedProvision, "第 2 条第 3 款人员轮换制度。"⟩])
    (externalFacts := ["派驻主体、军委领导体制、部队组成与员额确定依据及轮换制度执行情况。"])

theorem art2_structure_compliant_iff (f : Art2StructureFacts) :
    (art2StructureCompliant f = .established ↔
      f.dispatchedByCpgForMacaoDefense = .established ∧
      f.ledByCmc = .established ∧
      f.compositionAndSizeSetByMacaoDefenseNeeds = .established ∧
      f.implementsRotationSystem = .established) ∧
    (art2StructureCompliant f = .negated ↔
      f.dispatchedByCpgForMacaoDefense = .negated ∨
      f.ledByCmc = .negated ∨
      f.compositionAndSizeSetByMacaoDefenseNeeds = .negated ∨
      f.implementsRotationSystem = .negated) := by
  rcases f with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- 第 3 条：不干预澳门特区地方事务，以及特区政府在必要时向中央人民政府请求协助维持社会治安和救助灾害的权利。 -/
@[legal_model] def art3InterventionProhibited
    (isMacaoLocalAffair authorizedArt14Assistance : FactStatus) : FactStatus :=
  FactStatus.and isMacaoLocalAffair authorizedArt14Assistance.not

@[legal_model] def art3RequestPermitted
    (macaoGovDeemsNecessary forPublicOrderOrDisasterRelief : FactStatus) : FactStatus :=
  FactStatus.and macaoGovDeemsNecessary forPublicOrderOrDisasterRelief

@[legal_model] def art3Binding :
    LegalModel ((FactStatus → FactStatus → FactStatus) × (FactStatus → FactStatus → FactStatus)) :=
  (SourceText.mk ⟨.registered "cn_02_034", "1999-12-20", .ordinary 3, "1"⟩
    "澳门驻军不干预澳门特别行政区的地方事务。澳门特别行政区政府在必要时，可以向中央人民政府请求澳门驻军协助维持社会治安和救助灾害。").literalModel
    "第一分量判定未经第 14 条授权介入澳门地方事务触发不干预禁令；第二分量判定特区政府在必要时可就协助维持社会治安或救助灾害向中央人民政府提出请求。"
    "特区政府提出请求本身尚不足以派出部队，仍须经第 14 条第 1 款中央人民政府批准与中央军委命令。"
    (art3InterventionProhibited, art3RequestPermitted)
    (externalFacts := ["是否属地方事务、是否存在第 14 条批准授权、特区政府必要性判断与任务类型。"])

theorem art3_non_interference_and_request_iff (l a n t : FactStatus) :
    (art3InterventionProhibited l a = .established ↔ l = .established ∧ a = .negated) ∧
    (art3InterventionProhibited l a = .negated ↔ l = .negated ∨ a = .established) ∧
    (art3RequestPermitted n t = .established ↔ n = .established ∧ t = .established) ∧
    (art3RequestPermitted n t = .negated ↔ n = .negated ∨ t = .negated) := by
  cases l <;> cases a <;> cases n <;> cases t <;> decide

/-- 第 4 条：澳门驻军人员同时遵守全国性法律和澳门特别行政区法律的双重义务。 -/
@[legal_model] def art4DualLawCompliance
    (obeysNationalLaw obeysMacaoSarLaw : FactStatus) : FactStatus :=
  FactStatus.and obeysNationalLaw obeysMacaoSarLaw

@[legal_model] def art4Binding : LegalModel (FactStatus → FactStatus → FactStatus) :=
  (SourceText.mk ⟨.registered "cn_02_034", "1999-12-20", .ordinary 4, "1"⟩ "澳门驻军人员除须遵守全国性的法律外，还须遵守澳门特别行政区的法律。").literalModel
    "澳门驻军人员必须同时遵守全国性法律与澳门特别行政区法律，违反任一法域即不满足本条合规要求。"
    "违法后果及管辖另见第 19 条、第 20–27 条。"
    art4DualLawCompliance
    (externalFacts := ["行为是否符合全国性法律，以及是否符合澳门特别行政区法律。"])

theorem art4_dual_law_compliance_iff (n m : FactStatus) :
    (art4DualLawCompliance n m = .established ↔ n = .established ∧ m = .established) ∧
    (art4DualLawCompliance n m = .negated ↔ n = .negated ∨ m = .negated) := by
  cases n <;> cases m <;> decide

/-- 第 5 条与第 13 条第 3 款共同区分的费用负担主体。 -/
@[legal_model, legal_non_action] inductive MacaoCostBearer where
  | centralPeoplesGovernment
  | macaoSarGovernment
  deriving DecidableEq, Repr

@[legal_model] def art5CostBearerModel : LegalModel (List MacaoCostBearer) :=
  (SourceText.mk ⟨.registered "cn_02_034", "1999-12-20", .ordinary 5, "1"⟩ "澳门驻军费用由中央人民政府负担。").literalModel
    "第 5 条规定澳门驻军常规费用由中央人民政府负担（与第 13 条第 3 款澳门特区政府因公共用途换地负担所有费用形成对照）。"
    "仅覆盖澳门驻军常规费用，不替代第 13 条第 1 款军事用地无偿提供与第 3 款换地重建费用。"
    [.centralPeoplesGovernment]

@[legal_model] def art5CostBearerMapping : EnumerationMapping art5CostBearerModel :=
  art5CostBearerModel.mapAtoms [("中央人民政府", .centralPeoplesGovernment)]

@[legal_model, legal_organization_use] def art5CostBearerOrgRefs :
    OrganizationReferences art5CostBearerMapping :=
  art5CostBearerMapping.uniformOrgId CnLaw.Semantics.OrganizationAuthority.stateCouncilIdentity.expected

@[legal_model] def art5RegularExpenseBearer (isRegularGarrisonExpense : FactStatus) :
    Option MacaoCostBearer :=
  match isRegularGarrisonExpense with
  | .established => some .centralPeoplesGovernment
  | .negated | .undetermined => none

@[legal_model] def art5ExpenseBinding : LegalModel (FactStatus → Option MacaoCostBearer) :=
  art5CostBearerModel.withExpected art5RegularExpenseBearer
    "确属澳门驻军常规费用时由中央人民政府负担；属性否定或未决时 fail-closed 返回 none。"
    "澳门特区政府不承担第 5 条常规驻军费用。"

theorem art5_regular_expense_central_only (s : FactStatus) :
    (art5RegularExpenseBearer s = some .centralPeoplesGovernment ↔ s = .established) ∧
    (art5RegularExpenseBearer s = none ↔ s ≠ .established) ∧
    art5RegularExpenseBearer s ≠ some .macaoSarGovernment := by
  cases s <;> decide

/-! ## 第二章：澳门驻军的职责（第 6–9 条） -/

/-- 第 6 条明列的澳门驻军四项常态防务职责。 -/
@[legal_model, legal_non_action] inductive MacaoDefenseDuty where
  | preventAndResistAggression
  | performDefenseGuardDuty
  | manageMilitaryFacilities
  | handleForeignMilitaryMatters
  deriving DecidableEq, Repr

@[legal_model] def art6DefenseDutiesModel : LegalModel (List MacaoDefenseDuty) :=
  (SourceText.mk ⟨.registered "cn_02_034", "1999-12-20", .ordinary 6, "1"⟩
    "澳门驻军履行下列防务职责：\n\n（一）防备和抵抗侵略，保卫澳门特别行政区的安全；\n\n（二）担负防卫勤务；\n\n（三）管理军事设施；\n\n（四）承办有关的涉外军事事宜。").literalModel
    "第 6 条明列澳门驻军四项常态防务职责。"
    "不含第 3 条与第 14 条经特区请求并获中央批准后的协助维持治安和救助灾害任务。"
    [.preventAndResistAggression, .performDefenseGuardDuty,
     .manageMilitaryFacilities, .handleForeignMilitaryMatters]

@[legal_model] def art6DefenseDutiesMapping : EnumerationMapping art6DefenseDutiesModel :=
  art6DefenseDutiesModel.mapAtoms
    [("防备和抵抗侵略，保卫澳门特别行政区的安全", .preventAndResistAggression),
     ("担负防卫勤务", .performDefenseGuardDuty),
     ("管理军事设施", .manageMilitaryFacilities),
     ("承办有关的涉外军事事宜", .handleForeignMilitaryMatters)]

@[legal_model] def art6AuthorizedDefenseDuty (withinMacaoDefenseScope : FactStatus)
    (d : MacaoDefenseDuty) : FactStatus :=
  FactStatus.and withinMacaoDefenseScope (FactStatus.ofBool (art6DefenseDutiesModel.expected.contains d))

@[legal_model] def art6DutyBinding : LegalModel (FactStatus → MacaoDefenseDuty → FactStatus) :=
  art6DefenseDutiesModel.withExpected art6AuthorizedDefenseDuty
    "四项明列防务职责在属澳门防务范围时均属澳门驻军法定常态职责。"
    "不延伸至第 3 条禁止干预的澳门地方事务。"

theorem art6_defense_duties_complete (s : FactStatus) (d : MacaoDefenseDuty) :
    d ∈ art6DefenseDutiesModel.expected ∧ art6AuthorizedDefenseDuty s d = s := by
  cases s <;> cases d <;> decide

/-- 第 7 条：战争状态或澳门特区进入紧急状态时的全国性法律履职转换。 -/
@[legal_model] structure Art7EmergencyFacts where
  npcscDeclaredWar : FactStatus
  turmoilEndangeringUnityOrSecurity : FactStatus
  beyondMacaoGovControl : FactStatus
  npcscDeclaredMacaoEmergency : FactStatus
  cpgAppliedNationalLawsInMacao : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art7PerformUnderNationalLaw (f : Art7EmergencyFacts) : FactStatus :=
  let emergencyBranch := FactStatus.all
    [f.turmoilEndangeringUnityOrSecurity, f.beyondMacaoGovControl, f.npcscDeclaredMacaoEmergency]
  FactStatus.and (FactStatus.or f.npcscDeclaredWar emergencyBranch) f.cpgAppliedNationalLawsInMacao

@[legal_model] def art7Binding : LegalModel (Art7EmergencyFacts → FactStatus) :=
  (SourceText.mk ⟨.registered "cn_02_034", "1999-12-20", .ordinary 7, "1"⟩
    "在全国人民代表大会常务委员会决定宣布战争状态或者因澳门特别行政区内发生澳门特别行政区政府不能控制的危及国家统一或者安全的动乱而决定澳门特别行政区进入紧急状态时，澳门驻军根据中央人民政府决定在澳门特别行政区实施的全国性法律的规定履行职责。").literalModel
    "全国人大常委会宣布战争状态，或因澳门特区内发生特区政府不能控制的危及国家统一或安全之动乱而决定澳门进入紧急状态，并由中央人民政府决定在澳门实施有关全国性法律时，澳门驻军依该全国性法律履行职责。"
    "仅刻画第 7 条触发条件，不替代澳门基本法第 18 条第 4 款审查。"
    art7PerformUnderNationalLaw
    (externalFacts := ["全国人大常委会决定、动乱性质及可控性判断、中央人民政府决定在澳实施之全国性法律。"])

theorem art7_requires_cpg_order_and_trigger (f : Art7EmergencyFacts) :
    (art7PerformUnderNationalLaw f = .established ↔
      f.cpgAppliedNationalLawsInMacao = .established ∧
      (f.npcscDeclaredWar = .established ∨
        (f.turmoilEndangeringUnityOrSecurity = .established ∧
         f.beyondMacaoGovControl = .established ∧
         f.npcscDeclaredMacaoEmergency = .established))) ∧
    (art7PerformUnderNationalLaw f = .negated ↔
      f.cpgAppliedNationalLawsInMacao = .negated ∨
      (f.npcscDeclaredWar = .negated ∧
        (f.turmoilEndangeringUnityOrSecurity = .negated ∨
         f.beyondMacaoGovControl = .negated ∨
         f.npcscDeclaredMacaoEmergency = .negated))) := by
  rcases f with ⟨w, t, b, e, c⟩
  cases w <;> cases t <;> cases b <;> cases e <;> cases c <;> decide

/-- 第 8 条第 1 款明列的三类免受澳门特区执法人员检查、搜查和扣押对象。 -/
@[legal_model, legal_non_action] inductive MacaoEnforcementTarget where
  | weaponsAndSupplies
  | personnel
  | vehicle
  deriving DecidableEq, Repr

@[legal_model] def art8TargetsModel : LegalModel (List MacaoEnforcementTarget) :=
  (SourceText.mk ⟨.registered "cn_02_034", "1999-12-20", .ordinary 8, "1"⟩
    "澳门驻军的飞行器、舰船等武器装备和物资以及持有澳门驻军制发的证件或者证明文件的执行职务的人员和车辆，不受澳门特别行政区执法人员检查、搜查和扣押。").literalModel
    "第 8 条第 1 款区分澳门驻军的武器装备和物资、执行职务的人员与执行职务的车辆三类豁免对象。"
    "不涵盖第 8 条第 2 款另行保留的其他权利和豁免。"
    [.weaponsAndSupplies, .personnel, .vehicle]

@[legal_model] def art8TargetsMapping : EnumerationMapping art8TargetsModel :=
  art8TargetsModel.mapAtoms [("武器装备和物资", .weaponsAndSupplies), ("人员", .personnel), ("车辆", .vehicle)]

/-- 第 8 条第 1 款执法豁免判定：武器装备和物资直接豁免；人员和车辆须同时满足执行职务且持有驻军制发证件或证明文件。 -/
@[legal_model] def art8ExemptFromMacaoInspection (target : Option MacaoEnforcementTarget)
    (onDuty holdsGarrisonCertificate : FactStatus) : FactStatus :=
  match target with
  | some .weaponsAndSupplies => .established
  | some .personnel | some .vehicle => FactStatus.and onDuty holdsGarrisonCertificate
  | none => .undetermined

@[legal_model] def art8Binding :
    LegalModel (Option MacaoEnforcementTarget → FactStatus → FactStatus → FactStatus) :=
  art8TargetsModel.withExpected art8ExemptFromMacaoInspection
    "武器装备和物资无条件免受澳门特区执法人员检查、搜查和扣押；人员和车辆须同时具备执行职务与持有驻军制发证件或证明文件两项要件；对象类别未明时保持未定。"
    "第 1 款不成立时不排除第 8 条第 2 款保留的其他权利和豁免。"

@[legal_model] def art8p2PreservationBinding : LegalModel (FactStatus → FactStatus) :=
  (SourceText.mk ⟨.registered "cn_02_034", "1999-12-20", .ordinary 8, "2"⟩
    "澳门驻军和澳门驻军人员并享有在澳门特别行政区实施的法律规定的其他权利和豁免。").literalModel
    "在澳门特别行政区实施的法律另行规定权利或豁免的，澳门驻军和澳门驻军人员并行享有，不受第 8 条第 1 款范围限制。"
    "具体其他权利和豁免的内容须依在澳门实施的具体法律核定。"
    (fun grantedByMacaoApplicableLaw => grantedByMacaoApplicableLaw)
    (supporting := [art8TargetsModel.asRelatedSupport "第 8 条第 1 款直接执法豁免规则。"])

theorem art8_exemption_boundaries (d c p2 : FactStatus) :
    art8ExemptFromMacaoInspection (some .weaponsAndSupplies) d c = .established ∧
    (art8ExemptFromMacaoInspection (some .personnel) d c = .established ↔
      d = .established ∧ c = .established) ∧
    (art8ExemptFromMacaoInspection (some .personnel) d c = .negated ↔
      d = .negated ∨ c = .negated) ∧
    (art8ExemptFromMacaoInspection (some .vehicle) d c = .established ↔
      d = .established ∧ c = .established) ∧
    (art8ExemptFromMacaoInspection (some .vehicle) d c = .negated ↔
      d = .negated ∨ c = .negated) ∧
    art8ExemptFromMacaoInspection none d c = .undetermined ∧
    art8p2PreservationBinding.expected p2 = p2 := by
  cases d <;> cases c <;> cases p2 <;> decide

/-- 第 9 条：澳门驻军人员依法制止妨碍执行职务行为的权限。 -/
@[legal_model] def art9MayStopObstruction
    (isGarrisonPersonnel obstructsOfficialDuty compliesWithMacaoApplicableLaw : FactStatus) :
    FactStatus :=
  FactStatus.all [isGarrisonPersonnel, obstructsOfficialDuty, compliesWithMacaoApplicableLaw]

@[legal_model] def art9Binding :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  (SourceText.mk ⟨.registered "cn_02_034", "1999-12-20", .ordinary 9, "1"⟩
    "澳门驻军人员对妨碍其执行职务的行为，可以依照在澳门特别行政区实施的法律的规定采取措施予以制止。").literalModel
    "澳门驻军人员对妨碍其执行职务的行为，可依照在澳门特区实施的法律采取措施予以制止。"
    "制止措施必须符合在澳门特区实施之法律规定。"
    art9MayStopObstruction
    (externalFacts := ["驻军人员身份、妨碍执行职务事实及制止措施是否符合在澳门特区实施的法律。"])

theorem art9_stop_obstruction_iff (p o l : FactStatus) :
    (art9MayStopObstruction p o l = .established ↔
      p = .established ∧ o = .established ∧ l = .established) ∧
    (art9MayStopObstruction p o l = .negated ↔
      p = .negated ∨ o = .negated ∨ l = .negated) := by
  cases p <;> cases o <;> cases l <;> decide

/-! ## 第三章：澳门驻军与澳门特别行政区政府的关系（第 10–15 条） -/

/-- 第 10 条第 3 款明列的三类须征求澳门驻军意见的载体（比香港驻军法第 10 条第 2 款多出“草拟行政法规”）。 -/
@[legal_model, legal_non_action] inductive MacaoConsultationInstrument where
  | policyFormulation
  | billDrafting
  | adminRegulationDrafting
  deriving DecidableEq, Repr

@[legal_model] def art10InstrumentsModel : LegalModel (List MacaoConsultationInstrument) :=
  (SourceText.mk ⟨.registered "cn_02_034", "1999-12-20", .ordinary 10, "3"⟩
    "澳门特别行政区制定政策、拟定法案、草拟行政法规，涉及澳门驻军的，应当征求澳门驻军的意见。").literalModel
    "第 10 条第 3 款明列制定政策、拟定法案、草拟行政法规三类规范与决策载体，凡涉及澳门驻军即应当征求澳门驻军意见。"
    "草拟行政法规系《澳门特别行政区驻军法》特有的明文列举项。"
    [.policyFormulation, .billDrafting, .adminRegulationDrafting]

@[legal_model] def art10InstrumentsMapping : EnumerationMapping art10InstrumentsModel :=
  art10InstrumentsModel.mapAtoms
    [("制定政策", .policyFormulation), ("拟定法案", .billDrafting), ("草拟行政法规", .adminRegulationDrafting)]

@[legal_model] structure Art10ObligationsFacts where
  supportsDefenseAndSafeguardsRights : FactStatus
  safeguardsDutyRightsByLaw : FactStatus
  instrument : Option MacaoConsultationInstrument
  involvesGarrison : FactStatus
  consultedGarrison : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art10MacaoCompliant (f : Art10ObligationsFacts) : FactStatus :=
  let consultRequired :=
    match f.instrument with
    | some _ => f.involvesGarrison
    | none => .negated
  let consultGate :=
    match consultRequired with
    | .established => f.consultedGarrison
    | .negated => .established
    | .undetermined => .undetermined
  FactStatus.all [f.supportsDefenseAndSafeguardsRights, f.safeguardsDutyRightsByLaw, consultGate]

@[legal_model] def art10Binding : LegalModel (Art10ObligationsFacts → FactStatus) :=
  (SourceText.mk ⟨.registered "cn_02_034", "1999-12-20", .ordinary 10, "1"⟩ "澳门特别行政区政府应当支持澳门驻军履行防务职责，保障澳门驻军和澳门驻军人员的合法权益。").literalModel
    "第 10 条三款合取规定特区政府支持防务保障权益、特区以法律保障驻军履职权利与豁免、以及制定政策/拟定法案/草拟行政法规涉驻军时征求意见义务。"
    "不涉及驻军时不触发征求意见；是否涉及驻军未决时保持未定。"
    art10MacaoCompliant
    (methods := [.literal, .systematic])
    (supporting :=
      [⟨SourceText.mk ⟨.registered "cn_02_034", "1999-12-20", .ordinary 10, "2"⟩ "澳门特别行政区以法律保障澳门驻军和澳门驻军人员履行职责时应当享有的权利和豁免。",
        .relatedProvision, "第 10 条第 2 款以法律保障驻军履职权利和豁免义务。"⟩,
       art10InstrumentsModel.asRelatedSupport "第 10 条第 3 款三类载体征求意见义务。"])
    (externalFacts := ["支持保障情况、立法保障情况、载体类型、是否涉驻军及是否征求意见。"])

theorem art10_admin_regulation_involving_garrison_requires_consultation
    (inst : Option MacaoConsultationInstrument) (s l inv cons : FactStatus) :
    (art10MacaoCompliant ⟨s, l, inst, inv, cons⟩ = .established ↔
      s = .established ∧ l = .established ∧
        (inst = none ∨ inv = .negated ∨ (inv = .established ∧ cons = .established))) ∧
    (art10MacaoCompliant ⟨s, l, inst, inv, cons⟩ = .negated ↔
      s = .negated ∨ l = .negated ∨ (inst.isSome = true ∧ inv = .established ∧ cons = .negated)) := by
  cases inst with
  | none => cases s <;> cases l <;> cases inv <;> cases cons <;> decide
  | some i => cases i <;> cases s <;> cases l <;> cases inv <;> cases cons <;> decide

/-- 第 11 条：训练、演习等军事活动涉及澳门特区公共利益的事先通报义务。 -/
@[legal_model] def art11PriorNoticeRequired
    (conductingMilitaryActivity involvesMacaoPublicInterest : FactStatus) : FactStatus :=
  FactStatus.and conductingMilitaryActivity involvesMacaoPublicInterest

@[legal_model] def art11Binding : LegalModel (FactStatus → FactStatus → FactStatus) :=
  (SourceText.mk ⟨.registered "cn_02_034", "1999-12-20", .ordinary 11, "1"⟩
    "澳门驻军进行训练、演习等军事活动，涉及澳门特别行政区公共利益的，应当事先通报澳门特别行政区政府。").literalModel
    "澳门驻军进行训练、演习等军事活动涉及澳门特区公共利益的，应当事先通报澳门特区政府。"
    "属事先通报义务而非审批前置。"
    art11PriorNoticeRequired
    (externalFacts := ["是否进行训练、演习等军事活动；是否涉及澳门特区公共利益。"])

theorem art11_prior_notice_iff (a p : FactStatus) :
    (art11PriorNoticeRequired a p = .established ↔ a = .established ∧ p = .established) ∧
    (art11PriorNoticeRequired a p = .negated ↔ a = .negated ∨ p = .negated) := by
  cases a <;> cases p <;> decide

/-- 第 12 条第 4 款明列的非驻军禁止擅入军事禁区四类对象。 -/
@[legal_model, legal_non_action] inductive MacaoRestrictedZoneTarget where
  | externalPerson
  | vehicle
  | vessel
  | aircraft
  deriving DecidableEq, Repr

@[legal_model] def art12EntryTargetsModel : LegalModel (List MacaoRestrictedZoneTarget) :=
  (SourceText.mk ⟨.registered "cn_02_034", "1999-12-20", .ordinary 12, "4"⟩
    "澳门驻军以外的人员、车辆、船舶和飞行器未经澳门驻军最高指挥官或者其授权的军官批准，不得进入军事禁区。军事禁区的警卫人员有权依法制止擅自进入军事禁区和破坏、危害军事设施的行为。").literalModel
    "第 12 条第 4 款明列澳门驻军以外的人员、车辆、船舶和飞行器四类对象，须经最高指挥官或其授权军官批准方得进入军事禁区。"
    "警卫人员对擅自进入或破坏、危害军事设施的行为有权依法制止。"
    [.externalPerson, .vehicle, .vessel, .aircraft]

@[legal_model] def art12EntryTargetsMapping : EnumerationMapping art12EntryTargetsModel :=
  art12EntryTargetsModel.mapAtoms
    [("人员", .externalPerson), ("车辆", .vehicle), ("船舶", .vessel), ("飞行器", .aircraft)]

@[legal_model] structure Art12ZoneFacts where
  jointlyProtectsMilitaryFacilities : FactStatus
  delineatedJointly : FactStatus
  announcedByMacaoGov : FactStatus
  macaoGovAssistsZoneSecurity : FactStatus
  target : MacaoRestrictedZoneTarget
  attemptsOrEntersZone : FactStatus
  approvedByCommander : FactStatus
  approvedByAuthorizedOfficer : FactStatus
  harmsMilitaryFacility : FactStatus
  protectsNonMilitaryInterestsUnderMacaoLaw : FactStatus
  deriving DecidableEq, Repr

/-- 第 12 条第 2 款：军事禁区有效设立须经澳门驻军会同澳门特区政府划定并由特区政府宣布位置和范围（与第 1、3、5 款持续治理分开判定）。 -/
@[legal_model] def art12ZoneValidlyEstablished (f : Art12ZoneFacts) : FactStatus :=
  FactStatus.and f.delineatedJointly f.announcedByMacaoGov

/-- 第 12 条第 4 款前段：非驻军对象进入军事禁区合法，当且仅当获澳门驻军最高指挥官或其授权军官之一批准。 -/
@[legal_model] def art12ExternalEntryPermitted (f : Art12ZoneFacts) : FactStatus :=
  let listed := FactStatus.ofBool (art12EntryTargetsModel.expected.contains f.target)
  FactStatus.and listed (FactStatus.or f.approvedByCommander f.approvedByAuthorizedOfficer)

/-- 第 12 条第 3–4 款：警卫人员有权依法制止擅自进入军事禁区（显性限定于实际进入或试图进入行为域且未经批准）或破坏、危害军事设施的行为；
尚未申请、未进入且无破坏危害行为者不触发擅入制止。 -/
@[legal_model] def art12GuardMayStop (f : Art12ZoneFacts) : FactStatus :=
  let unauthorizedEntry := FactStatus.and f.attemptsOrEntersZone (art12ExternalEntryPermitted f).not
  FactStatus.or unauthorizedEntry f.harmsMilitaryFacility

/-- 第 12 条第 1、3、5 款：双方共同保护军事设施、澳门特区政府协助维护军事禁区安全及驻军依澳门法律保护禁区内自然资源/文物古迹/非军事权益三项持续治理义务（与第 2 款设立分开判定）。 -/
@[legal_model] def art12ZoneGovernanceCompliant (f : Art12ZoneFacts) : FactStatus :=
  FactStatus.all
    [f.jointlyProtectsMilitaryFacilities,
     f.macaoGovAssistsZoneSecurity,
     f.protectsNonMilitaryInterestsUnderMacaoLaw]

@[legal_model] def art12Binding :
    LegalModel ((Art12ZoneFacts → FactStatus) × (Art12ZoneFacts → FactStatus) ×
      (Art12ZoneFacts → FactStatus) × (Art12ZoneFacts → FactStatus)) :=
  (SourceText.mk ⟨.registered "cn_02_034", "1999-12-20", .ordinary 12, "1"⟩ "澳门驻军和澳门特别行政区政府共同保护澳门特别行政区内的军事设施。").literalModel
    "第 12 条五款分立建模：（1）第 2 款禁区设立（会同划定且由特区政府宣布）；（2）第 4 款前段非驻军准入批准；（3）第 3–4 款警卫制止权（显性以实际进入或试图进入为擅入行为域，叠加禁止破坏、危害军事设施）；（4）第 1、3、5 款持续治理合规（共同保护军事设施、特区政府协助维护安全、驻军依澳门法律保护非军事权益）。"
    "第 12 条第 3 款较香港驻军法额外明文载明禁止任何组织或者个人破坏、危害军事设施；禁区设立与持续治理分开判定，特区政府拒绝协助维护安全使治理合规否定而不改变设立或准入结论。"
    (art12ZoneValidlyEstablished, art12ExternalEntryPermitted, art12GuardMayStop,
     art12ZoneGovernanceCompliant)
    (methods := [.literal, .systematic])
    (supporting :=
      [⟨SourceText.mk ⟨.registered "cn_02_034", "1999-12-20", .ordinary 12, "2"⟩ "澳门驻军会同澳门特别行政区政府划定军事禁区。军事禁区的位置、范围由澳门特别行政区政府宣布。",
        .relatedProvision, "第 12 条第 2 款会同划定与特区宣布规则。"⟩,
       ⟨SourceText.mk ⟨.registered "cn_02_034", "1999-12-20", .ordinary 12, "3"⟩ "澳门特别行政区政府应当协助澳门驻军维护军事禁区的安全，禁止任何组织或者个人破坏、危害军事设施。",
        .relatedProvision, "第 12 条第 3 款特区协助维护安全及禁止破坏危害设施禁令。"⟩,
       art12EntryTargetsModel.asRelatedSupport "第 12 条第 4 款准入批准与警卫制止权。",
       ⟨SourceText.mk ⟨.registered "cn_02_034", "1999-12-20", .ordinary 12, "5"⟩ "澳门驻军对军事禁区内的自然资源、文物古迹以及非军事权益，应当依照澳门特别行政区的法律予以保护。",
        .relatedProvision, "第 12 条第 5 款禁区内非军事权益依法保护义务。"⟩])
    (externalFacts := ["共同保护设施事实、会同划定与宣布、特区协助维护安全、是否进入禁区与准入审批授权、是否破坏危害军事设施及非军事权益保护情况。"])

theorem art12_guard_may_stop_iff (f : Art12ZoneFacts) :
    (art12ZoneValidlyEstablished f = .established ↔
      f.delineatedJointly = .established ∧ f.announcedByMacaoGov = .established) ∧
    (art12ZoneValidlyEstablished f = .negated ↔
      f.delineatedJointly = .negated ∨ f.announcedByMacaoGov = .negated) ∧
    (art12ExternalEntryPermitted f = .established ↔
      f.approvedByCommander = .established ∨ f.approvedByAuthorizedOfficer = .established) ∧
    (art12ExternalEntryPermitted f = .negated ↔
      f.approvedByCommander = .negated ∧ f.approvedByAuthorizedOfficer = .negated) ∧
    (art12GuardMayStop f = .established ↔
      (f.attemptsOrEntersZone = .established ∧
        f.approvedByCommander = .negated ∧ f.approvedByAuthorizedOfficer = .negated) ∨
      f.harmsMilitaryFacility = .established) ∧
    (art12GuardMayStop f = .negated ↔
      (f.attemptsOrEntersZone = .negated ∨
        f.approvedByCommander = .established ∨ f.approvedByAuthorizedOfficer = .established) ∧
      f.harmsMilitaryFacility = .negated) ∧
    (art12ZoneGovernanceCompliant f = .established ↔
      f.jointlyProtectsMilitaryFacilities = .established ∧
      f.macaoGovAssistsZoneSecurity = .established ∧
      f.protectsNonMilitaryInterestsUnderMacaoLaw = .established) ∧
    (art12ZoneGovernanceCompliant f = .negated ↔
      f.jointlyProtectsMilitaryFacilities = .negated ∨
      f.macaoGovAssistsZoneSecurity = .negated ∨
      f.protectsNonMilitaryInterestsUnderMacaoLaw = .negated) ∧
    (∀ s : FactStatus,
      art12ZoneValidlyEstablished { f with macaoGovAssistsZoneSecurity := s } =
        art12ZoneValidlyEstablished f ∧
      art12ExternalEntryPermitted { f with macaoGovAssistsZoneSecurity := s } =
        art12ExternalEntryPermitted f) ∧
    (f.jointlyProtectsMilitaryFacilities = .established →
      f.protectsNonMilitaryInterestsUnderMacaoLaw = .established →
      art12ZoneGovernanceCompliant { f with macaoGovAssistsZoneSecurity := .established } = .established ∧
      art12ZoneGovernanceCompliant { f with macaoGovAssistsZoneSecurity := .undetermined } = .undetermined ∧
      art12ZoneGovernanceCompliant { f with macaoGovAssistsZoneSecurity := .negated } = .negated) ∧
    (f.attemptsOrEntersZone = .negated → f.harmsMilitaryFacility = .negated →
      art12GuardMayStop f = .negated) ∧
    (f.approvedByCommander = .established → f.harmsMilitaryFacility = .established →
      art12ExternalEntryPermitted f = .established ∧ art12GuardMayStop f = .established) := by
  rcases f with ⟨jp, d, a, assist, t, ent, c, o, h, p⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
  · cases d <;> cases a <;> simp [art12ZoneValidlyEstablished, FactStatus.and]
  · cases d <;> cases a <;> simp [art12ZoneValidlyEstablished, FactStatus.and]
  · cases t <;> cases c <;> cases o <;>
      simp [art12ExternalEntryPermitted, art12EntryTargetsModel, SourceText.literalModel,
        LegalModel.literal, FactStatus.ofBool, FactStatus.and, FactStatus.or]
  · cases t <;> cases c <;> cases o <;>
      simp [art12ExternalEntryPermitted, art12EntryTargetsModel, SourceText.literalModel,
        LegalModel.literal, FactStatus.ofBool, FactStatus.and, FactStatus.or]
  · cases t <;> cases ent <;> cases c <;> cases o <;> cases h <;>
      simp [art12GuardMayStop, art12ExternalEntryPermitted, art12EntryTargetsModel,
        SourceText.literalModel, LegalModel.literal, FactStatus.ofBool, FactStatus.and,
        FactStatus.or, FactStatus.not]
  · cases t <;> cases ent <;> cases c <;> cases o <;> cases h <;>
      simp [art12GuardMayStop, art12ExternalEntryPermitted, art12EntryTargetsModel,
        SourceText.literalModel, LegalModel.literal, FactStatus.ofBool, FactStatus.and,
        FactStatus.or, FactStatus.not]
  · cases jp <;> cases assist <;> cases p <;>
      simp [art12ZoneGovernanceCompliant, FactStatus.all, FactStatus.and]
  · cases jp <;> cases assist <;> cases p <;>
      simp [art12ZoneGovernanceCompliant, FactStatus.all, FactStatus.and]
  · intro hjp hp
    subst hjp; subst hp
    simp [art12ZoneGovernanceCompliant, FactStatus.all, FactStatus.and]
  · intro hent hh
    subst hent; subst hh
    simp [art12GuardMayStop, FactStatus.and, FactStatus.or]
  · intro hc hh
    subst hc; subst hh
    cases t <;> cases ent <;> cases o <;>
      simp [art12GuardMayStop, art12ExternalEntryPermitted, art12EntryTargetsModel,
        SourceText.literalModel, LegalModel.literal, FactStatus.ofBool, FactStatus.and,
        FactStatus.or, FactStatus.not]

/-- 第 13 条三款：军事用地由澳门特区政府无偿提供（第 1 款）、退出防务经中央批准无偿移交（第 2 款）、公共用途换地须中央批准并由澳门特区政府负担所有费用（第 3 款）。 -/
@[legal_model] structure Art13LandFacts where
  providedFreeByMacaoGov : FactStatus
  cpgApprovedPublicUse : FactStatus
  replacementSiteAgreedByCpg : FactStatus
  providesNewLandAndFacilities : FactStatus
  macaoBearsAllCosts : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art13CostBearerModel : LegalModel (List MacaoCostBearer) :=
  (SourceText.mk ⟨.registered "cn_02_034", "1999-12-20", .ordinary 13, "3"⟩
    "澳门特别行政区政府如需将澳门驻军的部分军事用地用于公共用途，必须经中央人民政府批准；经批准的，澳门特别行政区政府应当在中央人民政府同意的地点，为澳门驻军重新提供军事用地和军事设施，并负担所有费用。").literalModel
    "第 13 条第 3 款明确澳门特区政府因公共用途占用部分军事用地时，负担重新提供军事用地和军事设施的所有费用。"
    "与第 5 条中央人民政府负担常规驻军费用构成显性区分。"
    [.macaoSarGovernment]

@[legal_model] def art13CostBearerMapping : EnumerationMapping art13CostBearerModel :=
  art13CostBearerModel.mapAtoms [("澳门特别行政区政府", .macaoSarGovernment)]

@[legal_model] def art13PublicUseReallocationCompliant (f : Art13LandFacts) :
    FactStatus × MacaoCostBearer :=
  (FactStatus.all
    [f.providedFreeByMacaoGov, f.cpgApprovedPublicUse,
     f.replacementSiteAgreedByCpg, f.providesNewLandAndFacilities, f.macaoBearsAllCosts],
   .macaoSarGovernment)

@[legal_model] def art13ReturnHandoverTriggered (cpgApprovedNoLongerDefense : FactStatus) :
    FactStatus :=
  cpgApprovedNoLongerDefense

@[legal_model] def art13Binding :
    LegalModel ((FactStatus → FactStatus) × (Art13LandFacts → FactStatus × MacaoCostBearer)) :=
  (SourceText.mk ⟨.registered "cn_02_034", "1999-12-20", .ordinary 13, "1"⟩ "澳门驻军的军事用地由澳门特别行政区政府无偿提供。").literalModel
    "澳门驻军军事用地由澳门特区政府无偿提供；经中央批准不再用于防务目的的无偿移交特区政府；特区因公共用途占用部分用地的须经中央批准，在中央同意地点重建用地和设施并负担所有费用。"
    "第 13 条第 1 款明文无偿提供条款为《澳门特别行政区驻军法》特有规定。"
    (art13ReturnHandoverTriggered, art13PublicUseReallocationCompliant)
    (methods := [.literal, .systematic])
    (supporting :=
      [⟨SourceText.mk ⟨.registered "cn_02_034", "1999-12-20", .ordinary 13, "2"⟩ "澳门驻军的军事用地，经中央人民政府批准不再用于防务目的的，无偿移交澳门特别行政区政府。",
        .relatedProvision, "第 13 条第 2 款退出防务无偿移交。"⟩,
       art13CostBearerModel.asRelatedSupport "第 13 条第 3 款公共用途换地及费用归属。"])
    (externalFacts := ["无偿提供事实、中央批准与地点同意、重建用地设施与费用承担事实。"])

theorem art5_vs_art13_cost_bearer_contrast (f : Art13LandFacts) :
    art5RegularExpenseBearer .established = some .centralPeoplesGovernment ∧
    (art13PublicUseReallocationCompliant f).2 = .macaoSarGovernment := by
  exact ⟨rfl, rfl⟩

theorem art13_public_use_compliant_iff (s : FactStatus) (f : Art13LandFacts) :
    (art13ReturnHandoverTriggered s = s) ∧
    ((art13PublicUseReallocationCompliant f).1 = .established ↔
      f.providedFreeByMacaoGov = .established ∧
      f.cpgApprovedPublicUse = .established ∧
      f.replacementSiteAgreedByCpg = .established ∧
      f.providesNewLandAndFacilities = .established ∧
      f.macaoBearsAllCosts = .established) ∧
    ((art13PublicUseReallocationCompliant f).1 = .negated ↔
      f.providedFreeByMacaoGov = .negated ∨
      f.cpgApprovedPublicUse = .negated ∨
      f.replacementSiteAgreedByCpg = .negated ∨
      f.providesNewLandAndFacilities = .negated ∨
      f.macaoBearsAllCosts = .negated) ∧
    ((art13PublicUseReallocationCompliant f).2 = .macaoSarGovernment) := by
  rcases f with ⟨a, b, c, d, e⟩
  refine ⟨rfl, ?_, ?_, rfl⟩ <;> (cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide)

/-- 第 14 条：协助维持社会治安和救助灾害三级批准指挥链及“与执行任务相适应”之相关执法人员权力限定。 -/
@[legal_model, legal_non_action] inductive MacaoAssistanceMission where
  | maintainPublicOrder
  | disasterRelief
  deriving DecidableEq, Repr

@[legal_model] def art14MissionsModel : LegalModel (List MacaoAssistanceMission) :=
  (SourceText.mk ⟨.registered "cn_02_034", "1999-12-20", .ordinary 14, "1"⟩
    "澳门特别行政区政府向中央人民政府请求澳门驻军协助维持社会治安和救助灾害并经中央人民政府批准后，澳门驻军根据中央军事委员会的命令派出部队执行协助维持社会治安和救助灾害的任务，任务完成后即返回驻地。").literalModel
    "第 14 条第 1 款规定特区政府请求、中央人民政府批准与中央军委下令三级程序，覆盖协助维持社会治安和救助灾害两类任务。"
    "任务完成后驻军部队即返回驻地。"
    [.maintainPublicOrder, .disasterRelief]

@[legal_model] def art14MissionsMapping : EnumerationMapping art14MissionsModel :=
  art14MissionsModel.mapAtoms [("维持社会治安", .maintainPublicOrder), ("救助灾害", .disasterRelief)]

@[legal_model] structure Art14DeploymentFacts where
  mission : MacaoAssistanceMission
  macaoGovRequested : FactStatus
  cpgApproved : FactStatus
  cmcOrderedDispatch : FactStatus
  arrangedByMacaoGov : FactStatus
  commandedByCommanderOrAuthorized : FactStatus
  commensurateWithTask : FactStatus
  relevantMacaoEnforcementPower : FactStatus
  returnsUponCompletion : FactStatus
  deriving DecidableEq, Repr

/-- 第 14 条第 1–3 款全链合规：特别保留第 3 款「与其执行任务相适应」与「相关执法人员的权力」双重要件。 -/
@[legal_model] def art14FullOperationCompliant (f : Art14DeploymentFacts) : FactStatus :=
  let listed := FactStatus.ofBool (art14MissionsModel.expected.contains f.mission)
  FactStatus.all
    [listed, f.macaoGovRequested, f.cpgApproved, f.cmcOrderedDispatch,
     f.arrangedByMacaoGov, f.commandedByCommanderOrAuthorized,
     f.commensurateWithTask, f.relevantMacaoEnforcementPower, f.returnsUponCompletion]

@[legal_model] def art14Binding : LegalModel (Art14DeploymentFacts → FactStatus) :=
  art14MissionsModel.withExpected art14FullOperationCompliant
    "澳门驻军协助维持治安或救助灾害须完整满足请求—批准—军委命令—特区安排下驻军指挥官指挥—行使与执行任务相适应的澳门特区法律规定的相关执法人员权力—完成后返营全链要件。"
    "第 14 条第 3 款明文增加「与其执行任务相适应」及「相关执法人员」双重限定，超出任务相适应范围的权力行使不合规。"

theorem art14_disproportionate_power_rejected (f : Art14DeploymentFacts)
    (hdis : f.commensurateWithTask = .negated) :
    art14FullOperationCompliant f = .negated := by
  rcases f with ⟨m, r, a, o, arr, cmd, comm, pow, ret⟩
  simp only at hdis
  subst hdis
  cases m <;> cases r <;> cases a <;> cases o <;> cases arr <;> cases cmd <;> cases pow <;> cases ret <;> decide

theorem art14_full_operation_compliant_iff (f : Art14DeploymentFacts) :
    (art14FullOperationCompliant f = .established ↔
      f.macaoGovRequested = .established ∧
      f.cpgApproved = .established ∧
      f.cmcOrderedDispatch = .established ∧
      f.arrangedByMacaoGov = .established ∧
      f.commandedByCommanderOrAuthorized = .established ∧
      f.commensurateWithTask = .established ∧
      f.relevantMacaoEnforcementPower = .established ∧
      f.returnsUponCompletion = .established) ∧
    (art14FullOperationCompliant f = .negated ↔
      f.macaoGovRequested = .negated ∨
      f.cpgApproved = .negated ∨
      f.cmcOrderedDispatch = .negated ∨
      f.arrangedByMacaoGov = .negated ∨
      f.commandedByCommanderOrAuthorized = .negated ∨
      f.commensurateWithTask = .negated ∨
      f.relevantMacaoEnforcementPower = .negated ∨
      f.returnsUponCompletion = .negated) := by
  rcases f with ⟨m, r, a, o, arr, cmd, comm, pow, ret⟩
  constructor
  · simp [art14FullOperationCompliant, art14MissionsModel, SourceText.literalModel,
      LegalModel.literal, FactStatus.ofBool, FactStatus.all_eq_established_iff]
    cases m <;> simp
  · have hm : (art14MissionsModel.expected.elem m) = true := by cases m <;> rfl
    simp only [art14FullOperationCompliant, hm, FactStatus.ofBool,
      factStatus_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, reduceCtorEq, false_or]

/-- 第 15 条：澳门驻军与澳门特区政府建立必要联系、协商处理与驻军有关事宜。 -/
@[legal_model] def art15LiaisonCompliant
    (necessaryLiaisonEstablished handledByConsultation : FactStatus) : FactStatus :=
  FactStatus.and necessaryLiaisonEstablished handledByConsultation

@[legal_model] def art15Binding : LegalModel (FactStatus → FactStatus → FactStatus) :=
  (SourceText.mk ⟨.registered "cn_02_034", "1999-12-20", .ordinary 15, "1"⟩ "澳门驻军和澳门特别行政区政府应当建立必要的联系，协商处理与驻军有关的事宜。").literalModel
    "双方应当建立必要联系并通过协商处理与澳门驻军有关事宜。"
    "具体联系机制层级由双方在实务中安排。"
    art15LiaisonCompliant
    (externalFacts := ["是否建立必要联系渠道及是否协商处理涉驻军有关事宜。"])

theorem art15_liaison_compliant_iff (l c : FactStatus) :
    (art15LiaisonCompliant l c = .established ↔ l = .established ∧ c = .established) ∧
    (art15LiaisonCompliant l c = .negated ↔ l = .negated ∨ c = .negated) := by
  cases l <;> cases c <;> decide

/-! ## 第四章：澳门驻军人员的义务与纪律（第 16–19 条） -/

/-- 第 16 条明列的澳门驻军人员五项法定基本义务。 -/
@[legal_model, legal_non_action] inductive MacaoGarrisonDuty where
  | loyaltyAndSecurity
  | obeyLawsAndMilitaryDiscipline
  | respectOrgansSystemAndLifestyle
  | cherishPublicAndPrivateProperty
  | observeSocialMoralityAndCivility
  deriving DecidableEq, Repr

@[legal_model] def art16DutiesModel : LegalModel (List MacaoGarrisonDuty) :=
  (SourceText.mk ⟨.registered "cn_02_034", "1999-12-20", .ordinary 16, "1"⟩
    "澳门驻军人员应当履行下列义务：\n\n（一）忠于祖国，履行职责，维护祖国的安全、荣誉和利益，维护澳门的安全；\n\n（二）遵守全国性的法律和澳门特别行政区的法律，遵守军队的纪律；\n\n（三）尊重澳门特别行政区政权机构，尊重澳门特别行政区的社会制度和生活方式；\n\n（四）爱护澳门特别行政区的公共财产和澳门居民及其他人的私有财产；\n\n（五）遵守社会公德，讲究文明礼貌。").literalModel
    "第 16 条完整列举澳门驻军人员须同时履行的五项法定义务。"
    "违背第（二）项法律或军队纪律义务的具体后果另见第 19 条。"
    [.loyaltyAndSecurity, .obeyLawsAndMilitaryDiscipline, .respectOrgansSystemAndLifestyle,
     .cherishPublicAndPrivateProperty, .observeSocialMoralityAndCivility]

@[legal_model] def art16DutiesMapping : EnumerationMapping art16DutiesModel :=
  art16DutiesModel.mapAtoms
    [("忠于祖国，履行职责，维护祖国的安全、荣誉和利益，维护澳门的安全", .loyaltyAndSecurity),
     ("遵守全国性的法律和澳门特别行政区的法律，遵守军队的纪律", .obeyLawsAndMilitaryDiscipline),
     ("尊重澳门特别行政区政权机构，尊重澳门特别行政区的社会制度和生活方式", .respectOrgansSystemAndLifestyle),
     ("爱护澳门特别行政区的公共财产和澳门居民及其他人的私有财产", .cherishPublicAndPrivateProperty),
     ("遵守社会公德，讲究文明礼貌", .observeSocialMoralityAndCivility)]

@[legal_model] def art16AllDutiesFulfilled (statusOf : MacaoGarrisonDuty → FactStatus) : FactStatus :=
  FactStatus.all (art16DutiesModel.expected.map statusOf)

@[legal_model] def art16FulfillmentBinding :
    LegalModel ((MacaoGarrisonDuty → FactStatus) → FactStatus) :=
  art16DutiesModel.withExpected art16AllDutiesFulfilled
    "五项义务须全部履行，任一项确认未履行即整体不合规。"
    "具体履行状况须逐项核定。"

theorem art16_all_duties_fulfilled_iff (st : MacaoGarrisonDuty → FactStatus) :
    (art16AllDutiesFulfilled st = .established ↔
      ∀ d : MacaoGarrisonDuty, st d = .established) ∧
    (art16AllDutiesFulfilled st = .negated ↔
      ∃ d : MacaoGarrisonDuty, st d = .negated) := by
  unfold art16AllDutiesFulfilled art16DutiesModel
  simp only [SourceText.literalModel, LegalModel.literal, List.map,
    FactStatus.all_eq_established_iff, factStatus_all_eq_negated_iff,
    List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · constructor
    · intro h d; cases d <;> exact h _ (by simp)
    · intro h x hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact h _
  · constructor
    · rintro ⟨_, (rfl | rfl | rfl | rfl | rfl), hneg⟩ <;> exact ⟨_, hneg⟩
    · rintro ⟨d, hneg⟩; cases d <;> exact ⟨_, by simp, hneg⟩

/-- 第 17 条明列的澳门驻军人员不得参加的三类澳门本地组织。 -/
@[legal_model, legal_non_action] inductive ProhibitedMacaoOrgType where
  | politicalOrg
  | religiousOrg
  | socialOrg
  deriving DecidableEq, Repr

@[legal_model] def art17OrgTypesModel : LegalModel (List ProhibitedMacaoOrgType) :=
  (SourceText.mk ⟨.registered "cn_02_034", "1999-12-20", .ordinary 17, "1"⟩ "澳门驻军人员不得参加澳门的政治组织、宗教组织和社会团体。").literalModel
    "第 17 条禁止澳门驻军人员参加澳门的政治组织、宗教组织和社会团体。"
    "不改变军队内部依法开展的组织生活。"
    [.politicalOrg, .religiousOrg, .socialOrg]

@[legal_model] def art17OrgTypesMapping : EnumerationMapping art17OrgTypesModel :=
  art17OrgTypesModel.mapAtoms
    [("政治组织", .politicalOrg), ("宗教组织", .religiousOrg), ("社会团体", .socialOrg)]

@[legal_model, legal_organization_use] def art17OrgTypesOrgRefs :
    OrganizationReferences art17OrgTypesMapping :=
  art17OrgTypesMapping.orgRefs fun
    | .socialOrg => some (.organizationType CnLaw.Semantics.Constitution.IndependentPowers.socialGroupType)
    | _ => none

@[legal_model] def art17MembershipProhibited (isGarrisonPersonnel : FactStatus)
    (inPolitical inReligious inSocial : FactStatus) : FactStatus :=
  FactStatus.and isGarrisonPersonnel (FactStatus.or (FactStatus.or inPolitical inReligious) inSocial)

@[legal_model] def art17Binding :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  art17OrgTypesModel.withExpected art17MembershipProhibited
    "澳门驻军人员参加澳门政治组织、宗教组织或社会团体任一类均违反第 17 条禁令。"
    "任一类别未核定且其余未证成时保持未定。"

theorem art17_membership_prohibited_iff (p pol rel soc : FactStatus) :
    (art17MembershipProhibited p pol rel soc = .established ↔
      p = .established ∧ (pol = .established ∨ rel = .established ∨ soc = .established)) ∧
    (art17MembershipProhibited p pol rel soc = .negated ↔
      p = .negated ∨ (pol = .negated ∧ rel = .negated ∧ soc = .negated)) := by
  cases p <;> cases pol <;> cases rel <;> cases soc <;> decide

/-- 第 18 条：澳门驻军与澳门驻军人员非对称行为禁令。 -/
@[legal_model, legal_non_action] inductive MacaoArt18Subject where
  | garrisonUnit
  | garrisonPersonnel
  deriving DecidableEq, Repr

@[legal_model] def art18SubjectsModel : LegalModel (List MacaoArt18Subject) :=
  (SourceText.mk ⟨.registered "cn_02_034", "1999-12-20", .ordinary 18, "1"⟩
    "澳门驻军和澳门驻军人员不得以任何形式从事营利性经营活动。澳门驻军人员并不得从事与军人职责不相称的其他任何活动。").literalModel
    "澳门驻军与澳门驻军人员均不得以任何形式从事营利性经营活动，澳门驻军人员并不得从事与军人职责不相称的其他任何活动。"
    "与军人职责不相称属开放标准，由外部结合军队纪律核定。"
    [.garrisonUnit, .garrisonPersonnel]

@[legal_model] def art18SubjectsMapping : EnumerationMapping art18SubjectsModel :=
  art18SubjectsModel.mapAtoms [("澳门驻军", .garrisonUnit), ("澳门驻军人员", .garrisonPersonnel)]

@[legal_model] def art18ActivityProhibited (subj : MacaoArt18Subject)
    (forProfitBusiness incompatibleWithMilitaryDuty : FactStatus) : FactStatus :=
  match subj with
  | .garrisonUnit => forProfitBusiness
  | .garrisonPersonnel => FactStatus.or forProfitBusiness incompatibleWithMilitaryDuty

@[legal_model] def art18Binding :
    LegalModel (MacaoArt18Subject → FactStatus → FactStatus → FactStatus) :=
  art18SubjectsModel.withExpected art18ActivityProhibited
    "对澳门驻军机构直接适用营利性经营禁令；对澳门驻军人员同时适用营利性经营禁令及与军人职责不相称的其他活动禁令。"
    "机构越权干预地方事务另受第 3 条规制。"

theorem art18_personnel_broader_than_unit (subj : MacaoArt18Subject) (fp inc : FactStatus) :
    (art18ActivityProhibited .garrisonUnit fp inc = fp) ∧
    (art18ActivityProhibited .garrisonPersonnel fp inc = FactStatus.or fp inc) ∧
    (art18ActivityProhibited .garrisonPersonnel .negated .established = .established ∧
     art18ActivityProhibited .garrisonUnit .negated .established = .negated) ∧
    (subj = .garrisonPersonnel → fp = .negated → inc = .undetermined →
      art18ActivityProhibited subj fp inc = .undetermined) := by
  cases subj <;> cases fp <;> cases inc <;> decide

/-- 第 19 条：违法法律责任与违纪纪律处分双轨规则。 -/
@[legal_model] structure MacaoArt19Outcome where
  pursueLegalLiability : FactStatus
  imposeDisciplinarySanction : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art19Accountability
    (violatesNationalLaw violatesMacaoLaw violatesMilitaryDiscipline : FactStatus) :
    MacaoArt19Outcome :=
  { pursueLegalLiability := FactStatus.or violatesNationalLaw violatesMacaoLaw
    imposeDisciplinarySanction := violatesMilitaryDiscipline }

@[legal_model] def art19Binding :
    LegalModel (FactStatus → FactStatus → FactStatus → MacaoArt19Outcome) :=
  (SourceText.mk ⟨.registered "cn_02_034", "1999-12-20", .ordinary 19, "1"⟩ "澳门驻军人员违反全国性的法律和澳门特别行政区的法律的，依法追究法律责任。").literalModel
    "违反全国性法律或澳门特区法律的依法追究法律责任；违反军队纪律的给予纪律处分；两轨并行。"
    "不替代第 20 条刑事管辖划分或具体处分裁量。"
    art19Accountability
    (methods := [.literal, .systematic])
    (supporting :=
      [⟨SourceText.mk ⟨.registered "cn_02_034", "1999-12-20", .ordinary 19, "2"⟩ "澳门驻军人员违反军队纪律的，给予纪律处分。",
        .relatedProvision, "第 19 条第 2 款违纪处分轨。"⟩])
    (externalFacts := ["是否违反全国性法律、是否违反澳门特区法律、是否违反军队纪律。"])

theorem art19_dual_track_iff (n m d : FactStatus) :
    ((art19Accountability n m d).pursueLegalLiability = .established ↔
      n = .established ∨ m = .established) ∧
    ((art19Accountability n m d).pursueLegalLiability = .negated ↔
      n = .negated ∧ m = .negated) ∧
    ((art19Accountability n m d).imposeDisciplinarySanction = d) := by
  cases n <;> cases m <;> cases d <;> decide

/-! ## 第六章：附则（第 28–30 条） -/

/-- 第 28 条：军事司法机关与澳门特区司法机关和有关执法机关协商进行司法联系与相互协助。 -/
@[legal_model] def art28JudicialAssistanceAuthorized
    (involvesMilitaryAndMacaoOrgans agreedViaConsultation : FactStatus) : FactStatus :=
  FactStatus.and involvesMilitaryAndMacaoOrgans agreedViaConsultation

@[legal_model] def art28Binding : LegalModel (FactStatus → FactStatus → FactStatus) :=
  (SourceText.mk ⟨.registered "cn_02_034", "1999-12-20", .ordinary 28, "1"⟩
    "军事司法机关可以与澳门特别行政区司法机关和有关执法机关通过协商进行司法方面的联系和相互提供协助。").literalModel
    "军事司法机关与澳门特区司法机关（涵盖检察院与法院）及有关执法机关可通过协商进行司法联系和相互协助。"
    "以双方协商为前提，属赋权性协助机制。"
    art28JudicialAssistanceAuthorized
    (externalFacts := ["参与机关资格及双方协商达成情况。"])

theorem art28_judicial_assistance_iff (o c : FactStatus) :
    (art28JudicialAssistanceAuthorized o c = .established ↔
      o = .established ∧ c = .established) ∧
    (art28JudicialAssistanceAuthorized o c = .negated ↔
      o = .negated ∨ c = .negated) := by
  cases o <;> cases c <;> decide

/-- 第 29 条：全国人民代表大会常务委员会专属解释权。 -/
@[legal_model, legal_non_action] inductive MacaoInterpretationOrgan where
  | npcStandingCommittee
  | otherOrgan
  deriving DecidableEq, Repr

attribute [legal_auxiliary "用于对照非全国人大常委会的其他机关不享有第 29 条专属法定解释权"]
  MacaoInterpretationOrgan.otherOrgan

@[legal_model] def art29InterpreterModel : LegalModel (List MacaoInterpretationOrgan) :=
  (SourceText.mk ⟨.registered "cn_02_034", "1999-12-20", .ordinary 29, "1"⟩ "本法的解释权属于全国人民代表大会常务委员会。").literalModel
    "第 29 条将《澳门特别行政区驻军法》的法定解释权专属授予全国人民代表大会常务委员会。"
    "终局立法解释权归全国人大常委会。"
    [.npcStandingCommittee]

@[legal_model] def art29InterpreterMapping : EnumerationMapping art29InterpreterModel :=
  art29InterpreterModel.mapAtoms [("全国人民代表大会常务委员会", .npcStandingCommittee)]

@[legal_model, legal_organization_use] def art29InterpreterOrgRefs :
    OrganizationReferences art29InterpreterMapping :=
  art29InterpreterMapping.uniformOrgId CnLaw.Semantics.OrganizationAuthority.npcscIdentity.expected

@[legal_model] def art29HasInterpretationPower (org : MacaoInterpretationOrgan) : Bool :=
  org == .npcStandingCommittee

@[legal_model] def art29PowerBinding : LegalModel (MacaoInterpretationOrgan → Bool) :=
  art29InterpreterModel.withExpected art29HasInterpretationPower
    "仅全国人民代表大会常务委员会享有第 29 条本法解释权。"
    "其他机关不享有本条法定解释权。"

theorem art29_only_npcsc_has_interpretation_power (org : MacaoInterpretationOrgan) :
    art29HasInterpretationPower org = true ↔ org = .npcStandingCommittee := by
  cases org <;> decide

/-- 第 30 条：精确公历施行日期边界（1999 年 12 月 20 日），非法公历日 fail-closed 返回 `none`。 -/
@[legal_model] def art30EffectiveDate : Ymd := ⟨1999, 12, 20⟩

@[legal_model] def art30IsInForceOn (queryDate : Ymd) : Option Bool :=
  if !queryDate.valid then none
  else some (art30EffectiveDate.le queryDate)

@[legal_model] def art30Binding : LegalModel (Ymd × (Ymd → Option Bool)) :=
  (SourceText.mk ⟨.registered "cn_02_034", "1999-12-20", .ordinary 30, "1"⟩ "本法自1999年12月20日起施行。").literalModel
    "本法自 1999 年 12 月 20 日起施行；当日及之后合法公历日返回 some true，此前合法公历日返回 some false，非法公历日 fail-closed 返回 none。"
    "仅刻画第 30 条明文施行起点。"
    (art30EffectiveDate, art30IsInForceOn)
    (assumptions := ["施行当日计入有效区间，采用公历 Ymd 精确日序比较。"])

theorem art30_effective_date_boundaries :
    art30IsInForceOn ⟨1999, 12, 19⟩ = some false ∧
    art30IsInForceOn ⟨1999, 12, 20⟩ = some true ∧
    art30IsInForceOn ⟨1999, 12, 21⟩ = some true ∧
    art30IsInForceOn ⟨1999, 2, 29⟩ = none := by
  decide

theorem art30_in_force_iff (d : Ymd) :
    (art30IsInForceOn d = none ↔ d.valid = false) ∧
    (art30IsInForceOn d = some true ↔ d.valid = true ∧ art30EffectiveDate.le d = true) ∧
    (art30IsInForceOn d = some false ↔ d.valid = true ∧ art30EffectiveDate.le d = false) := by
  unfold art30IsInForceOn
  cases hv : d.valid <;> cases hle : art30EffectiveDate.le d <;> simp

end CnLaw.Semantics.Constitutional.MacaoGarrison.DutiesAndRelations
