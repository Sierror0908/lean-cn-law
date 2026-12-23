import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国消防法》设施与通道管理（2021-04-29 第二次修正并施行）

先检验第28条明列禁令，再按第60条第一款七项逐项核对单位处罚、个人择一处罚
和拒不改正后的执行费用。每次检验同一行为人、同一事件，不合并罚款，不决定裁量。
金额为整数分。未核事实保留未定。官方文本及修正决定见双语映射 fire-protection。
-/

namespace CnLaw.Semantics.FireProtection
open CnLaw CnLaw.Organization

@[legal_source] def art28 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_034", "2021-04-29", 28, "1"⟩
  quotation := "任何单位、个人不得损坏、挪用或者擅自拆除、停用消防设施、器材，不得埋压、圈占、遮挡消火栓或者占用防火间距，不得占用、堵塞、封闭疏散通道、安全出口、消防车通道。人员密集场所的门窗不得设置影响逃生和灭火救援的障碍物。"

/-- 第28条行为事实。各字段默认未核定，每个列举组内任一行为成立即可。 -/
@[legal_model] structure Conduct where
  /-- 损坏、挪用或者擅自拆除、停用消防设施、器材。 -/
  equipment : FactStatus := .undetermined
  /-- 埋压、圈占、遮挡消火栓或者占用防火间距。 -/
  hydrantOrSpacing : FactStatus := .undetermined
  /-- 占用、堵塞、封闭疏散通道或安全出口。 -/
  evacuation : FactStatus := .undetermined
  /-- 占用、堵塞、封闭消防车通道。 -/
  fireLane : FactStatus := .undetermined
  /-- 是否人员密集场所。 -/
  crowded : FactStatus := .undetermined
  /-- 在门窗设置影响逃生和灭火救援的障碍物。 -/
  barrier : FactStatus := .undetermined

/-- 单位或个人的行为是否落入第28条明列范围。 -/
@[legal_model] def prohibited (c : Conduct) : FactStatus :=
  c.equipment.or (c.hydrantOrSpacing.or (c.evacuation.or
    (c.fireLane.or (c.crowded.and c.barrier))))

@[legal_model] def prohibitionModel : LegalModel (Conduct → FactStatus) :=
  ⟨{ source := art28
     methods := [.literal]
     conclusion := "并列禁令任一即足，人员密集场所限定门窗障碍物，不限定通道。"
     scopeNote := "单位和个人的行为禁令，不直接判定处罚。"
     externalFacts := ["场所性质、行为及障碍物影响由外部核定。"] }, prohibited⟩

@[legal_auxiliary "三值析取成立的辅助定理"]
private theorem or_established (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-- 通道禁令不以已经妨碍消防车通行为要件。 -/
theorem prohibited_iff (c : Conduct) :
    prohibited c = .established ↔ c.equipment = .established ∨
      c.hydrantOrSpacing = .established ∨ c.evacuation = .established ∨
      c.fireLane = .established ∨ c.crowded = .established ∧ c.barrier = .established := by
  simp only [prohibited, or_established, FactStatus.and_eq_established_iff]

@[legal_source] def art60p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_034", "2021-04-29", 60, "1"⟩
  quotation := "单位违反本法规定，有下列行为之一的，责令改正，处五千元以上五万元以下罚款：\n（一）消防设施、器材或者消防安全标志的配置、设置不符合国家标准、行业标准，或者未保持完好有效的；\n（二）损坏、挪用或者擅自拆除、停用消防设施、器材的；\n（三）占用、堵塞、封闭疏散通道、安全出口或者有其他妨碍安全疏散行为的；\n（四）埋压、圈占、遮挡消火栓或者占用防火间距的；\n（五）占用、堵塞、封闭消防车通道，妨碍消防车通行的；\n（六）人员密集场所在门窗上设置影响逃生和灭火救援的障碍物的；\n（七）对火灾隐患经消防救援机构通知后不及时采取措施消除的。"

/-- 第60条第一款法定项次，依次为配置维护、设施侵害、疏散、消火栓或间距、
消防车通道、门窗障碍物、通知后未及时采取措施消除隐患。 -/
@[legal_model, legal_non_action] inductive Item where
  | maintenance | equipment | evacuation | hydrantOrSpacing | fireLane | barrier | hazard
  deriving DecidableEq

/-- 在第28条事实之外，逐项补充第60条独有的事实。 -/
@[legal_model] structure Facts extends Conduct where
  /-- 第一项配置、设置不符合标准。 -/
  nonstandard : FactStatus := .undetermined
  /-- 第一项未保持完好有效。 -/
  notMaintained : FactStatus := .undetermined
  /-- 第三项其他妨碍安全疏散行为。 -/
  otherObstruction : FactStatus := .undetermined
  /-- 第五项妨碍消防车通行。 -/
  impedes : FactStatus := .undetermined
  /-- 第七项消防救援机构对火灾隐患的通知。 -/
  notified : FactStatus := .undetermined
  /-- 第七项未及时采取措施消除该隐患。 -/
  untimely : FactStatus := .undetermined

/-- 逐项判断，多个项次可以同时成立。 -/
@[legal_model] def matchesItem (f : Facts) : Item → FactStatus
  | .maintenance => f.nonstandard.or f.notMaintained
  | .equipment => f.equipment
  | .evacuation => f.evacuation.or f.otherObstruction
  | .hydrantOrSpacing => f.hydrantOrSpacing
  | .fireLane => f.fireLane.and f.impedes
  | .barrier => f.crowded.and f.barrier
  | .hazard => f.notified.and f.untimely

/-- 已核主体为单位时，检验该项责令改正并处罚款的候选金额（分）。 -/
@[legal_model] def unitOrderAndFine (f : Facts) (i : Item) (fen : Nat) : FactStatus :=
  (matchesItem f i).and (.ofBool (decide (500000 ≤ fen ∧ fen ≤ 5000000)))

@[legal_model] def unitModel : LegalModel (Facts → Item → Nat → FactStatus) :=
  ⟨{ source := art60p1
     methods := [.literal, .systematic]
     supporting := [⟨art28, .relatedProvision, "同版第28条列举禁令，与处罚构成分别核对。"⟩]
     conclusion := "违反本法的七类行为分别检验，第三项保留其他妨碍疏散行为，第五项另要求妨碍通行。单位改正与罚款并列，两端含本数。"
     scopeNote := "单位在该项下的法定基本处罚，不推断最终应罚额或多项并罚。"
     assumptions := ["以分计，逐项核验。"]
     externalFacts := ["单位身份、标准适用、通行影响、通知及是否及时采取措施。"] },
   unitOrderAndFine⟩

/-- 单位任何项次、任何金额的充要条件。 -/
theorem unit_iff (f : Facts) (i : Item) (n : Nat) :
    unitOrderAndFine f i n = .established ↔
      matchesItem f i = .established ∧ 500000 ≤ n ∧ n ≤ 5000000 := by
  simp only [unitOrderAndFine, FactStatus.and_eq_established_iff]
  by_cases h : 500000 ≤ n ∧ n ≤ 5000000 <;> simp [h, FactStatus.ofBool]

/-- 第三项开放列举与第五项附加条件不可互换。 -/
theorem passage_iff (f : Facts) :
    (matchesItem f .evacuation = .established ↔
      f.evacuation = .established ∨ f.otherObstruction = .established) ∧
    (matchesItem f .fireLane = .established ↔
      f.fireLane = .established ∧ f.impedes = .established) := by
  exact ⟨or_established _ _, FactStatus.and_eq_established_iff _ _⟩

/-- 配置维护为择一，门窗和隐患两项各需同时具备两个事实。 -/
theorem other_items_iff (f : Facts) :
    (matchesItem f .maintenance = .established ↔
      f.nonstandard = .established ∨ f.notMaintained = .established) ∧
    (matchesItem f .equipment = f.equipment) ∧
    (matchesItem f .hydrantOrSpacing = f.hydrantOrSpacing) ∧
    (matchesItem f .barrier = .established ↔
      f.crowded = .established ∧ f.barrier = .established) ∧
    (matchesItem f .hazard = .established ↔
      f.notified = .established ∧ f.untimely = .established) := by
  simp only [matchesItem, or_established, FactStatus.and_eq_established_iff, and_self]

/-- 禁令成立时，第五项仍随通行影响的认定分别成立、否定或未定。 -/
theorem lane_distinction (f : Facts) (h : f.fireLane = .established) :
    prohibited f.toConduct = .established ∧ matchesItem f .fireLane = f.impedes := by
  constructor
  · simp [prohibited_iff, h]
  · simp only [matchesItem, h]
    cases f.impedes <;> rfl

@[legal_source] def art60p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_034", "2021-04-29", 60, "2"⟩
  quotation := "个人有前款第二项、第三项、第四项、第五项行为之一的，处警告或者五百元以下罚款。"

/-- 个人候选处罚只能择一，警告与零元罚款分开。 -/
@[legal_model, legal_non_action] inductive Sanction where
  | warning
  | fine (fen : Nat)

attribute [legal_auxiliary "警告候选处罚分支，用于核验第60条第2款个人择一处罚"] Sanction.warning
attribute [legal_auxiliary "正整数分候选罚款分支，用于核验第60条第2款五百元以下罚款边界"] Sanction.fine

/-- 已核主体为个人时，第二款只转引第二至五项。 -/
@[legal_model] def personal (f : Facts) (i : Item) (s : Sanction) : FactStatus :=
  match i with
  | .equipment | .evacuation | .hydrantOrSpacing | .fireLane =>
    match s with
    | .warning => matchesItem f i
    | .fine n => (matchesItem f i).and (.ofBool (decide (0 < n ∧ n ≤ 50000)))
  | _ => .negated

@[legal_model] def personalModel : LegalModel (Facts → Item → Sanction → FactStatus) :=
  ⟨{ source := art60p2
     methods := [.literal, .systematic]
     supporting := [⟨art60p1, .relatedProvision, "同版第一款第二至五项提供行为要件。"⟩]
     conclusion := "个人处罚限所引四项，警告与罚款择一，罚款上限含五百元。"
     scopeNote := "只检验第二款候选处罚，不推断其他条款责任。"
     assumptions := ["正整数分表示实际罚款，零表示未罚款，一分不是明文最低罚额。"]
     externalFacts := ["个人身份和所引行为事实。"] }, personal⟩

/-- 任意候选处罚同时受转引范围、行为事实与金额约束。 -/
theorem personal_iff (f : Facts) (i : Item) (s : Sanction) :
    personal f i s = .established ↔
      (i = .equipment ∨ i = .evacuation ∨ i = .hydrantOrSpacing ∨ i = .fireLane) ∧
      matchesItem f i = .established ∧
      (s = .warning ∨ ∃ n, s = .fine n ∧ 0 < n ∧ n ≤ 50000) := by
  have amount (n : Nat) : FactStatus.ofBool (decide (0 < n ∧ n ≤ 50000)) = .established ↔
      0 < n ∧ n ≤ 50000 := by
    by_cases h : 0 < n ∧ n ≤ 50000 <;> simp [h, FactStatus.ofBool]
  cases i <;> cases s <;>
    simp only [personal, FactStatus.and_eq_established_iff, amount] <;> simp

@[legal_source] def art60p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_034", "2021-04-29", 60, "3"⟩
  quotation := "有本条第一款第三项、第四项、第五项、第六项行为，经责令改正拒不改正的，强制执行，所需费用由违法行为人承担。"

/-- 第三款强制执行及违法行为人负担所需费用。ordered 为实际责令改正，
refused 为针对该命令的拒不改正，不能由应当责令或处罚结果代填。 -/
@[legal_model] def enforcementAndCosts (f : Facts) (i : Item)
    (ordered refused : FactStatus) : FactStatus :=
  match i with
  | .evacuation | .hydrantOrSpacing | .fireLane | .barrier =>
    (matchesItem f i).and (ordered.and refused)
  | _ => .negated

@[legal_model] def executionModel :
    LegalModel (Facts → Item → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art60p3
     methods := [.literal, .systematic]
     supporting := [⟨art60p1, .relatedProvision, "同版第一款第三至六项界定执行对象。"⟩,
       ⟨art60p2, .relatedProvision, "第二款个人处罚项次不替代第三款列举。"⟩]
     conclusion := "第三至六项须经责令改正且拒不改正，执行费用由违法行为人承担。"
     scopeNote := "只判断本款条件，不推断责令权限、其他执行程序已完成或费用数额。"
     externalFacts := ["违法行为人、同一事项的有效责令及其后拒不改正事实。"] },
   enforcementAndCosts⟩

/-- 两个程序条件均不可省略，第二项和第六项分别体现两款的不同边界。 -/
theorem enforcement_iff (f : Facts) (i : Item) (ordered refused : FactStatus) :
    enforcementAndCosts f i ordered refused = .established ↔
      (i = .evacuation ∨ i = .hydrantOrSpacing ∨ i = .fireLane ∨ i = .barrier) ∧
      matchesItem f i = .established ∧ ordered = .established ∧ refused = .established := by
  cases i <;> simp [enforcementAndCosts, FactStatus.and_eq_established_iff]

/-- 同一组已核事实下，个人处罚和强制执行的转引范围互不包含。 -/
theorem distinct_lists (f : Facts) (he : f.equipment = .established)
    (hc : f.crowded = .established) (hb : f.barrier = .established) :
    personal f .equipment .warning = .established ∧
    enforcementAndCosts f .equipment .established .established = .negated ∧
    personal f .barrier .warning = .negated ∧
    enforcementAndCosts f .barrier .established .established = .established := by
  simp [personal, enforcementAndCosts, matchesItem, he, hc, hb, FactStatus.and]

/-- 合成边界回归。疏散通道已被堵塞，不要求另有妨碍疏散行为。 -/
theorem fine_edges :
    let f : Facts := { evacuation := .established }
    [0, 1, 499999, 500000, 500001, 4999999, 5000000, 5000001].map
      (unitOrderAndFine f .evacuation) =
        [.negated, .negated, .negated, .established, .established, .established,
         .established, .negated] ∧
    [0, 1, 49999, 50000, 50001].map (fun n => personal f .evacuation (.fine n)) =
        [.negated, .established, .established, .established, .negated] ∧
    personal f .evacuation .warning = .established := by decide

/-- 合成反例。通行影响未明、明确未妨碍、拒不改正未明及未责令分别检验。 -/
theorem lane_edges :
    let f : Facts := { fireLane := .established }
    prohibited f.toConduct = .established ∧
    unitOrderAndFine f .fireLane 500000 = .undetermined ∧
    personal { f with impedes := .negated } .fireLane .warning = .negated ∧
    let g := { f with impedes := FactStatus.established }
    enforcementAndCosts g .fireLane .established .undetermined = .undetermined ∧
    enforcementAndCosts g .fireLane .negated .established = .negated ∧
    enforcementAndCosts g .fireLane .established .established = .established := by decide

/-! ## 逐条原文—规则机器核验投影 -/

@[legal_model, legal_non_action] inductive ObstructionsClause where
  | art28p1FacilityAndPassage
  | art28p1CrowdedBarriers
  | art60p1UnitPenaltyIntro
  | art60p2PersonalPenalty
  | art60p3ForcedExecution
  deriving DecidableEq, Repr

@[legal_model] def art28p1S1Model : LegalModel (List ObstructionsClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_034", "2021-04-29"⟩ 28 "1"
    "任何单位、个人不得损坏、挪用或者擅自拆除、停用消防设施、器材，不得埋压、圈占、遮挡消火栓或者占用防火间距，不得占用、堵塞、封闭疏散通道、安全出口、消防车通道。").literalModel
    "任何单位、个人不得损坏、挪用、擅自拆除停用消防设施器材，不得埋压圈占遮挡消火栓或占用防火间距，不得占用堵塞封闭疏散通道、安全出口、消防车通道。"
    "仅核对第 28 条第 1 款第 1 句。"
    [.art28p1FacilityAndPassage]
@[legal_model] def art28p1S1Map : LegalModel.EnumerationMapping art28p1S1Model :=
  art28p1S1Model.mapSingleExplicit "任何单位、个人不得损坏、挪用或者擅自拆除、停用消防设施、器材，不得埋压、圈占、遮挡消火栓或者占用防火间距，不得占用、堵塞、封闭疏散通道、安全出口、消防车通道"
  [.art28p1FacilityAndPassage]
@[norm_projection] def art28p1S1Projection : LegalModel.EnumerationProjection art28p1S1Model :=
  art28p1S1Map.statement .prohibition "任何单位、个人"
    (decode := art28p1S1Map.decodeExact
      "不得损坏、挪用或者擅自拆除、停用消防设施、器材，不得埋压、圈占、遮挡消火栓或者占用防火间距，不得占用、堵塞、封闭疏散通道、安全出口、消防车通道"
      "任何单位、个人不得损坏、挪用或者擅自拆除、停用消防设施、器材，不得埋压、圈占、遮挡消火栓或者占用防火间距，不得占用、堵塞、封闭疏散通道、安全出口、消防车通道")

@[legal_model] def art28p1S2Model : LegalModel (List ObstructionsClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_034", "2021-04-29"⟩ 28 "1"
    "人员密集场所的门窗不得设置影响逃生和灭火救援的障碍物。").literalModel
    "人员密集场所的门窗不得设置影响逃生和灭火救援的障碍物。"
    "仅核对第 28 条第 1 款第 2 句。"
    [.art28p1CrowdedBarriers]
@[legal_model] def art28p1S2Map : LegalModel.EnumerationMapping art28p1S2Model :=
  art28p1S2Model.mapSingleExplicit "人员密集场所的门窗不得设置影响逃生和灭火救援的障碍物" [.art28p1CrowdedBarriers]
@[norm_projection] def art28p1S2Projection : LegalModel.EnumerationProjection art28p1S2Model :=
  art28p1S2Map.statement .prohibition "人员密集场所"
    (decode := art28p1S2Map.decodeExact
      "门窗不得设置影响逃生和灭火救援的障碍物"
      "人员密集场所的门窗不得设置影响逃生和灭火救援的障碍物")

@[legal_model] def art60p1IntroModel : LegalModel (List ObstructionsClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_034", "2021-04-29"⟩ 60 "1"
    "单位违反本法规定，有下列行为之一的，责令改正，处五千元以上五万元以下罚款：").literalModel
    "单位违反本法规定有法定七项行为之一的，责令改正，处五千元以上五万元以下罚款。"
    "仅核对第 60 条第 1 款统领句。"
    [.art60p1UnitPenaltyIntro]
@[legal_model] def art60p1IntroMap : LegalModel.EnumerationMapping art60p1IntroModel :=
  art60p1IntroModel.mapSingleExplicit "单位违反本法规定，有下列行为之一的，责令改正，处五千元以上五万元以下罚款：" [.art60p1UnitPenaltyIntro]
@[norm_projection] def art60p1IntroProjection : LegalModel.EnumerationProjection art60p1IntroModel :=
  art60p1IntroMap.statement .penalty "单位"
    (decode := art60p1IntroMap.decodeExact
      "责令改正，处五千元以上五万元以下罚款"
      "单位违反本法规定，有下列行为之一的，责令改正，处五千元以上五万元以下罚款：")
    (prerequisites := ["违反本法规定，有下列行为之一"])
    (quantityConstraint := some "五千元以上五万元以下罚款")

@[legal_model] def art60p1ItemsModel : LegalModel (List Item) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_034", "2021-04-29"⟩ 60 "1"
    "（一）消防设施、器材或者消防安全标志的配置、设置不符合国家标准、行业标准，或者未保持完好有效的；\n（二）损坏、挪用或者擅自拆除、停用消防设施、器材的；\n（三）占用、堵塞、封闭疏散通道、安全出口或者有其他妨碍安全疏散行为的；\n（四）埋压、圈占、遮挡消火栓或者占用防火间距的；\n（五）占用、堵塞、封闭消防车通道，妨碍消防车通行的；\n（六）人员密集场所在门窗上设置影响逃生和灭火救援的障碍物的；\n（七）对火灾隐患经消防救援机构通知后不及时采取措施消除的。").literalModel
    "第 60 条第 1 款列举的七项单位消防违法行为。"
    "覆盖第 60 条第 1 款全部七项子目原文并绑定 `Item` 七项构造子。"
    [.maintenance, .equipment, .evacuation, .hydrantOrSpacing, .fireLane, .barrier, .hazard]
@[legal_model] def art60p1ItemsMap : LegalModel.EnumerationMapping art60p1ItemsModel :=
  art60p1ItemsModel.mapAtoms [
    ("（一）消防设施、器材或者消防安全标志的配置、设置不符合国家标准、行业标准，或者未保持完好有效的；", .maintenance),
    ("（二）损坏、挪用或者擅自拆除、停用消防设施、器材的；", .equipment),
    ("（三）占用、堵塞、封闭疏散通道、安全出口或者有其他妨碍安全疏散行为的；", .evacuation),
    ("（四）埋压、圈占、遮挡消火栓或者占用防火间距的；", .hydrantOrSpacing),
    ("（五）占用、堵塞、封闭消防车通道，妨碍消防车通行的；", .fireLane),
    ("（六）人员密集场所在门窗上设置影响逃生和灭火救援的障碍物的；", .barrier),
    ("（七）对火灾隐患经消防救援机构通知后不及时采取措施消除的。", .hazard)]

@[legal_model] def art60p2Model : LegalModel (List ObstructionsClause) :=
  art60p2.literalModel
    "个人有前款第二项至第五项行为之一的，处警告或者五百元以下罚款。"
    "仅核对第 60 条第 2 款。"
    [.art60p2PersonalPenalty]
@[legal_model] def art60p2Map : LegalModel.EnumerationMapping art60p2Model :=
  art60p2Model.mapSingleExplicit "个人有前款第二项、第三项、第四项、第五项行为之一的，处警告或者五百元以下罚款" [.art60p2PersonalPenalty]
@[norm_projection] def art60p2Projection : LegalModel.EnumerationProjection art60p2Model :=
  art60p2Map.statement .penalty "个人"
    (decode := art60p2Map.decodeExact
      "处警告或者五百元以下罚款"
      "个人有前款第二项、第三项、第四项、第五项行为之一的，处警告或者五百元以下罚款")
    (prerequisites := ["有前款第二项、第三项、第四项、第五项行为之一"])
    (quantityConstraint := some "五百元以下罚款")

@[legal_model] def art60p3Model : LegalModel (List ObstructionsClause) :=
  art60p3.literalModel
    "有第一款第三至六项行为经责令改正拒不改正的，强制执行，所需费用由违法行为人承担。"
    "仅核对第 60 条第 3 款。"
    [.art60p3ForcedExecution]
@[legal_model] def art60p3Map : LegalModel.EnumerationMapping art60p3Model :=
  art60p3Model.mapSingleExplicit "有本条第一款第三项、第四项、第五项、第六项行为，经责令改正拒不改正的，强制执行，所需费用由违法行为人承担" [.art60p3ForcedExecution]
@[norm_projection] def art60p3Projection : LegalModel.EnumerationProjection art60p3Model :=
  art60p3Map.statement .penalty "违法行为人"
    (decode := art60p3Map.decodeExact
      "强制执行，所需费用由违法行为人承担"
      "有本条第一款第三项、第四项、第五项、第六项行为，经责令改正拒不改正的，强制执行，所需费用由违法行为人承担")
    (prerequisites := ["有本条第一款第三项、第四项、第五项、第六项行为，经责令改正拒不改正"])

end CnLaw.Semantics.FireProtection
