import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国防洪法》第五章 · 紧急防汛期
1998年1月1日起施行，采用2016年7月2日第三次修正本。
https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=51433

第41条第2款宣布条件及与《中华人民共和国防汛条例》第23条的主体对照，
第42条两种清障路径，第45条调用及财物善后。均按一次具体查询判断，
事实分成立、否定、未定。否定只排除所查条文路径，不推定其他权限不存在。
-/
namespace CnLaw.Semantics.FloodControl.Emergency
open CnLaw CnLaw.Organization

/-! ## 宣布权限与实际期间分开 -/

@[legal_source] def declarationText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_028", "2016-07-02", 41, "2"⟩
  quotation := "当江河、湖泊的水情接近保证水位或者安全流量，水库水位接近设计洪水位，或者防洪工程设施发生重大险情时，有关县级以上人民政府防汛指挥机构可以宣布进入紧急防汛期。"

/-- 按 mayDeclare 的后四项输入区分江河湖泊的两个接近指标、水库接近指标及工程险情。 -/
@[legal_model, legal_non_action] inductive Trigger where
  | level | flow | reservoir | danger
  deriving DecidableEq

@[legal_model] def triggers : LegalModel (List Trigger) :=
  ⟨{ source := declarationText, methods := [.literal]
     conclusion := "按 mayDeclare 的后四项输入区分江河湖泊的两个接近指标、水库接近指标及工程险情。"
     scopeNote := "词组定位指标，不省略各自的水体、接近程度或设施条件。" },
    [.level, .flow, .reservoir, .danger]⟩

@[legal_model] def triggersMapping : LegalModel.EnumerationMapping triggers :=
  { entries := [
      ("保证水位", [.level]),
      ("安全流量", [.flow]),
      ("设计洪水位", [.reservoir]),
      ("重大险情", [.danger])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 主体是否为有关县级以上人民政府防汛指挥机构。其后依次为江河湖泊水情
接近保证水位、接近安全流量、水库接近设计洪水位、工程设施重大险情。 -/
@[legal_model] def mayDeclare (command level flow reservoir danger : FactStatus) : FactStatus :=
  command.and ((level.or flow).or (reservoir.or danger))

@[legal_model] def declaration : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := declarationText, methods := [.literal]
     conclusion := "有关县级及以上政府的防汛指挥机构遇任一所列情形即可宣布，不要求多种险情同时出现。"
     scopeNote := "只判可以宣布，不推定已经宣布或仍在紧急防汛期。"
     externalFacts := ["机构身份、层级及关联性，各项接近程度和重大险情由外部核定。"] }, mayDeclare⟩

@[legal_auxiliary "三值事实析取的真值表引理，供宣布、紧急处置与善后证明共用，不判断法定条件"]
private theorem or_established (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem mayDeclare_iff (c l f r d : FactStatus) :
    mayDeclare c l f r d = .established ↔ c = .established ∧
      (l = .established ∨ f = .established ∨ r = .established ∨ d = .established) := by
  simp only [mayDeclare, FactStatus.and_eq_established_iff, or_established, or_assoc]

-- 未核定的险情在无其他已知触发项时保留未定。
example :
    mayDeclare .established .negated .negated .negated .undetermined = .undetermined ∧
    mayDeclare .established .negated .negated .negated .negated = .negated ∧
    mayDeclare .established .negated .negated .established .undetermined = .established ∧
    mayDeclare .negated .established .established .established .established = .negated := by decide

/-- 《中华人民共和国防汛条例》2011年1月8日第二次修订，第23条第二句。
https://xzfg.moj.gov.cn/front/law/detail?LawID=1586
https://swj.sz.gov.cn/xxgk/zfxxgkml/lsgd/zcfg/content/post_2946475.html -/
@[legal_source] def regulationText : LawSource.SourceText where
  provision := ⟨.registered "1586", "2011-01-08", 23, "1"⟩
  quotation := "当江河、湖泊、水库的水情接近保证水位或者安全流量时，或者防洪工程设施发生重大险情，情况紧急时，县级以上地方人民政府可以宣布进入紧急防汛期，并报告上级人民政府防汛指挥部。"

/-- 对同一拟署名主体分别核对两条明列的身份。两个事实独立输入，容许兼具或未定。 -/
@[legal_model] def namedActors (command localGovernment : FactStatus) :
    FactStatus × FactStatus :=
  (mayDeclare command .established .negated .negated .negated, localGovernment)

@[legal_model] def actorComparison : LegalModel
    (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := declarationText, methods := [.literal]
     supporting := [⟨regulationText, .companionNorm, "仅对照第23条明列的县级以上地方人民政府。"⟩]
     conclusion := "共同水情下，法律列有关县级以上人民政府防汛指挥机构，条例列县级以上地方人民政府。"
     scopeNote := "仅核对明列主体，不判断行为归属、报告履行或规范适用优先性。"
     assumptions := ["合成对照固定江河水情接近保证水位且情况紧急，其余触发项否定。"]
     externalFacts := ["同一主体是否分别具有两条要求的身份。"] }, namedActors⟩

/-- 仅具其一身份的双向见证；不能由名称差异推出个案越权。 -/
theorem actor_difference :
    namedActors .established .negated = (.established, .negated) ∧
    namedActors .negated .established = (.negated, .established) ∧
    namedActors .established .undetermined = (.established, .undetermined) := by decide

/-! ## 限期清障与特定工程紧急处置 -/

@[legal_source] def clearanceText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_028", "2016-07-02", 42, "1"⟩
  quotation := "对河道、湖泊范围内阻碍行洪的障碍物，按照谁设障、谁清除的原则，由防汛指挥机构责令限期清除；逾期不清除的，由防汛指挥机构组织强行清除，所需费用由设障者承担。"

/-- 河道与湖泊均属限期清障的位置范围。 -/
@[legal_model, legal_non_action] inductive WaterBody where
  | riverChannel | lake
  deriving DecidableEq

@[legal_model] def clearanceWaters : LegalModel (List WaterBody) :=
  ⟨{ source := clearanceText, methods := [.literal]
     conclusion := "河道与湖泊均属限期清障的位置范围。"
     scopeNote := "仅对应 inRiverOrLake，阻碍行洪另查。" },
    [.riverChannel, .lake]⟩

@[legal_model] def clearanceWatersMapping : LegalModel.EnumerationMapping clearanceWaters :=
  { entries := [
      ("河道", [.riverChannel]),
      ("湖泊", [.lake])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第一项为防汛指挥机构责令设障者限期清除，第二项为组织强行清除、由设障者负担所需费用。
后两项输入分别核对本次责令期限已过及障碍物仍未清除。 -/
@[legal_model] def clearance (inRiverOrLake impedes overdue remains : FactStatus) :
    FactStatus × FactStatus :=
  let order := inRiverOrLake.and impedes
  (order, order.and (overdue.and remains))

@[legal_model] def clearanceRule : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := clearanceText, methods := [.literal]
     conclusion := "范围与阻碍行洪共同触发限期清除，逾期仍未清除才进入强清及费用归责。"
     scopeNote := "无需紧急防汛期，不推算期限长短、实际支出或已履行情况。"
     externalFacts := ["障碍物位置、行洪影响、责令所定期限及履行情况。"] }, clearance⟩

theorem clearance_iff (z i o r : FactStatus) :
    ((clearance z i o r).1 = .established ↔ z = .established ∧ i = .established) ∧
    ((clearance z i o r).2 = .established ↔
      z = .established ∧ i = .established ∧ o = .established ∧ r = .established) := by
  simp [clearance, FactStatus.and_eq_established_iff, and_assoc]

@[legal_source] def disposalText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_028", "2016-07-02", 42, "2"⟩
  quotation := "在紧急防汛期，国家防汛指挥机构或者其授权的流域、省、自治区、直辖市防汛指挥机构有权对壅水、阻水严重的桥梁、引道、码头和其他跨河工程设施作出紧急处置。"

/-- 国家防指对应 national，后四项共用防汛指挥机构这一中心词，对应 basinOrProvince。 -/
@[legal_model, legal_non_action] inductive Command where
  | national | basin | province | autonomousRegion | municipality
  deriving DecidableEq

@[legal_model] def disposalCommands : LegalModel (List Command) :=
  ⟨{ source := disposalText, methods := [.literal]
     conclusion := "国家防指对应 national，后四项共用防汛指挥机构这一中心词，对应 basinOrProvince。"
     scopeNote := "仅列机构类别，后四类须另核国家防指授权。" },
    [.national, .basin, .province, .autonomousRegion, .municipality]⟩

@[legal_model] def disposalCommandsMapping : LegalModel.EnumerationMapping disposalCommands :=
  { entries := [
      ("国家防汛指挥机构", [.national]),
      ("流域", [.basin]),
      ("省", [.province]),
      ("自治区", [.autonomousRegion]),
      ("直辖市", [.municipality])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 前三类及原文明示的其他跨河工程设施均属工程类别。 -/
@[legal_model, legal_non_action] inductive Facility where
  | bridge | approach | wharf | otherCrossing
  deriving DecidableEq

@[legal_model] def disposalFacilities : LegalModel (List Facility) :=
  ⟨{ source := disposalText, methods := [.literal]
     conclusion := "前三类及原文明示的其他跨河工程设施均属工程类别。"
     scopeNote := "对应 listed，兜底仍限跨河工程设施，个案归类与严重性另查。" },
    [.bridge, .approach, .wharf, .otherCrossing]⟩

@[legal_model] def disposalFacilitiesMapping : LegalModel.EnumerationMapping disposalFacilities :=
  { entries := [
      ("桥梁", [.bridge]),
      ("引道", [.approach]),
      ("码头", [.wharf]),
      ("其他跨河工程设施", [.otherCrossing])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 国家防指直接适格；流域或省级防指须经国家防指授权。末两项为工程类别及壅水、阻水严重性。 -/
@[legal_model] def mayDispose (emergency national basinOrProvince authorized listed severe :
    FactStatus) : FactStatus :=
  emergency.and ((national.or (basinOrProvince.and authorized)).and (listed.and severe))

@[legal_model] def disposal : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := disposalText, methods := [.literal]
     conclusion := "授权仅修饰流域及省级防汛指挥机构。紧急处置不以第一款逾期为条件。"
     scopeNote := "桥梁、引道、码头和其他跨河工程设施，省级含自治区、直辖市。"
     externalFacts := ["紧急防汛期实际状态、机构身份和授权范围、工程归类、壅水或阻水严重性。"] },
    mayDispose⟩

theorem disposal_iff (e n b a l s : FactStatus) :
    mayDispose e n b a l s = .established ↔ e = .established ∧
      (n = .established ∨ b = .established ∧ a = .established) ∧
      l = .established ∧ s = .established := by
  simp only [mayDispose, FactStatus.and_eq_established_iff, or_established]

example :
    (clearance .established .established .negated .established).2 = .negated ∧
    (clearance .established .established .established .negated).2 = .negated ∧
    (clearance .established .established .established .established).2 = .established ∧
    mayDispose .established .established .negated .undetermined .established .established = .established ∧
    mayDispose .established .negated .established .undetermined .established .established = .undetermined ∧
    mayDispose .established .negated .established .negated .established .established = .negated ∧
    mayDispose .established .negated .established .established .established .established = .established := by
  decide

/-! ## 调用与善后 -/

@[legal_source] def mobilizationText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_028", "2016-07-02", 45, "1"⟩
  quotation := "在紧急防汛期，防汛指挥机构根据防汛抗洪的需要，有权在其管辖范围内调用物资、设备、交通运输工具和人力，决定采取取土占地、砍伐林木、清除阻水障碍物和其他必要的紧急措施；必要时，公安、交通等有关部门按照防汛指挥机构的决定，依法实施陆地和水面交通管制。"

/-- 调用对象包括三类财物和人力。 -/
@[legal_model, legal_non_action] inductive Resource where
  | supplies | equipment | transport | personnel
  deriving DecidableEq

@[legal_model] def mobilizationObjects : LegalModel (List Resource) :=
  ⟨{ source := mobilizationText, methods := [.literal]
     conclusion := "调用对象包括三类财物和人力。"
     scopeNote := "限定 mayMobilize 的查询范围，不证明实际调用。" },
    [.supplies, .equipment, .transport, .personnel]⟩

@[legal_model] def mobilizationObjectsMapping : LegalModel.EnumerationMapping mobilizationObjects :=
  { entries := [
      ("物资", [.supplies]),
      ("设备", [.equipment]),
      ("交通运输工具", [.transport]),
      ("人力", [.personnel])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 调用对象限定为物资、设备、交通运输工具和人力。 -/
@[legal_model] def mayMobilize (command emergency needed inJurisdiction : FactStatus) : FactStatus :=
  (command.and emergency).and (needed.and inJurisdiction)

@[legal_model] def mobilization : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := mobilizationText, methods := [.literal]
     conclusion := "防汛指挥机构的调用权同时受实际期间、防汛抗洪需要及管辖范围限制。"
     scopeNote := "只查列举对象的调用，不判其他紧急措施或交通管制。"
     externalFacts := ["防汛指挥机构身份、紧急防汛期是否存续、需要及管辖范围。"] }, mayMobilize⟩

theorem mobilization_iff (c e n j : FactStatus) :
    mayMobilize c e n j = .established ↔
      c = .established ∧ e = .established ∧ n = .established ∧ j = .established := by
  simp only [mayMobilize, FactStatus.and_eq_established_iff, and_assoc]

/-- 即使水情满足宣布条件，实际期间未定或尚未进入，仍不能肯定调用权。 -/
theorem declaration_not_entry (period : FactStatus) :
    mayDeclare .established .undetermined .established .undetermined .undetermined = .established ∧
    mayMobilize .established period .established .established = period := by
  cases period <;> decide

@[legal_source] def returnText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_028", "2016-07-02", 45, "2"⟩
  quotation := "依照前款规定调用的物资、设备、交通运输工具等，在汛期结束后应当及时归还；造成损坏或者无法归还的，按照国务院有关规定给予适当补偿或者作其他处理。取土占地、砍伐林木的，在汛期结束后依法向有关部门补办手续；有关地方人民政府对取土后的土地组织复垦，对砍伐的林木组织补种。"

/-- 损坏与无法归还分别对应 damaged 和 impossible，可同时成立。 -/
@[legal_model, legal_non_action] inductive Ground where
  | damage | impossibility
  deriving DecidableEq

@[legal_model] def handlingGrounds : LegalModel (List Ground) :=
  ⟨{ source := returnText, methods := [.literal]
     conclusion := "损坏与无法归还分别对应 damaged 和 impossible，可同时成立。"
     scopeNote := "只列处理事由，不决定给付方式或到期日。" },
    [.damage, .impossibility]⟩

@[legal_model] def handlingGroundsMapping : LegalModel.EnumerationMapping handlingGrounds :=
  { entries := [
      ("造成损坏", [.damage]),
      ("无法归还", [.impossibility])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def returnObjects : LegalModel (List Resource) :=
  ⟨{ source := returnText, methods := [.literal]
     conclusion := "第二款明列前三类财物，未将人力列为归还对象。"
     scopeNote := "仅列明示词项，不穷尽“等”的外延，aftercare 仍须核实依前款实际调用。" },
    [.supplies, .equipment, .transport]⟩

@[legal_model] def returnObjectsMapping : LegalModel.EnumerationMapping returnObjects :=
  { entries := [
      ("物资", [.supplies]),
      ("设备", [.equipment]),
      ("交通运输工具", [.transport])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 对依前款实际调用的财物，分别查汛期结束后的及时归还要求与补偿或其他处理事由。
前者只表示一般要求的时间条件已到，不推断现实可返还。 -/
@[legal_model] def aftercare (called seasonEnded damaged impossible : FactStatus) :
    FactStatus × FactStatus :=
  (called.and seasonEnded, called.and (damaged.or impossible))

@[legal_model] def propertyRule : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := returnText, methods := [.literal]
     supporting := [⟨mobilizationText, .relatedProvision, "仅查依第一款已调用的财物，不能从有权调用推出已调用。"⟩]
     conclusion := "归还时点看汛期结束。损坏或无法归还任一即列入补偿或其他处理的事由。"
     scopeNote := "不将人力当作财物，不判断补偿到期日、方式、数额或取土砍伐善后。"
     externalFacts := ["财物是否依前款调用、当地汛期是否结束、损坏和无法归还事实。"] }, aftercare⟩

theorem aftercare_iff (c s d i : FactStatus) :
    ((aftercare c s d i).1 = .established ↔ c = .established ∧ s = .established) ∧
    ((aftercare c s d i).2 = .established ↔
      c = .established ∧ (d = .established ∨ i = .established)) := by
  simp [aftercare, FactStatus.and_eq_established_iff, or_established]

-- 已损坏但可归还时两项可以并存。无法归还不能自动解释为确定金钱给付。
example :
    aftercare .established .negated .established .negated = (.negated, .established) ∧
    aftercare .established .established .established .negated = (.established, .established) ∧
    aftercare .established .established .negated .negated = (.established, .negated) ∧
    aftercare .established .undetermined .negated .established = (.undetermined, .established) ∧
    aftercare .negated .established .established .established = (.negated, .negated) := by decide

/-! ## NormVerify 逐条原文—规则机器对照投影（第41、42、45条） -/

/-- 第41条第1款：省级人民政府防汛指挥机构规定汛期起止日期。 -/
@[legal_model, legal_non_action] inductive Art41p1Duty where
  | prescribeFloodSeasonDates
  deriving DecidableEq, Repr

@[legal_model] def art41p1Scope : LegalModel (List Art41p1Duty) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_028", "2016-07-02"⟩ (.ordinary 41) "1"
    "省、自治区、直辖市人民政府防汛指挥机构根据当地的洪水规律，规定汛期起止日期。").literalModel
    "省级人民政府防汛指挥机构根据当地洪水规律规定汛期起止日期。"
    "对应第41条第1款。"
    [.prescribeFloodSeasonDates]

@[legal_model] def art41p1Mapping : LegalModel.EnumerationMapping art41p1Scope :=
  art41p1Scope.mapSingle "省、自治区、直辖市人民政府防汛指挥机构根据当地的洪水规律，规定汛期起止日期"

@[norm_projection] def art41p1Projection : LegalModel.EnumerationProjection art41p1Scope :=
  art41p1Mapping.statement .authority "省、自治区、直辖市人民政府防汛指挥机构"
    (decode := art41p1Mapping.decodeWrapped "省、自治区、直辖市人民政府防汛指挥机构")

/-- 第41条第2款：有关县级以上人民政府防汛指挥机构宣布进入紧急防汛期权限。 -/
@[legal_model, legal_non_action] inductive Art41p2Power where
  | declareEmergencyFloodPeriod
  deriving DecidableEq, Repr

@[legal_model] def art41p2Scope : LegalModel (List Art41p2Power) :=
  ⟨declaration.reading, [.declareEmergencyFloodPeriod]⟩

@[legal_model] def art41p2Mapping : LegalModel.EnumerationMapping art41p2Scope :=
  art41p2Scope.mapSingle "当江河、湖泊的水情接近保证水位或者安全流量，水库水位接近设计洪水位，或者防洪工程设施发生重大险情时，有关县级以上人民政府防汛指挥机构可以宣布进入紧急防汛期"

@[norm_projection] def art41p2Projection : LegalModel.EnumerationProjection art41p2Scope :=
  art41p2Mapping.statement .authority "有关县级以上人民政府防汛指挥机构"
    (decode := art41p2Mapping.decodeWrapped "当江河、湖泊的水情接近保证水位或者安全流量，水库水位接近设计洪水位，或者防洪工程设施发生重大险情时，有关县级以上人民政府防汛指挥机构")
    (prerequisites := ["当江河、湖泊的水情接近保证水位或者安全流量，水库水位接近设计洪水位，或者防洪工程设施发生重大险情时"])

/-- 第42条第1款：防汛指挥机构责令限期清障与强行清除程序。 -/
@[legal_model, legal_non_action] inductive Art42p1Proc where
  | orderOrForceObstacleClearance
  deriving DecidableEq, Repr

@[legal_model] def art42p1Scope : LegalModel (List Art42p1Proc) :=
  ⟨clearanceRule.reading, [.orderOrForceObstacleClearance]⟩

@[legal_model] def art42p1Mapping : LegalModel.EnumerationMapping art42p1Scope :=
  art42p1Scope.mapSingle "对河道、湖泊范围内阻碍行洪的障碍物，按照谁设障、谁清除的原则，由防汛指挥机构责令限期清除；逾期不清除的，由防汛指挥机构组织强行清除，所需费用由设障者承担"

@[norm_projection] def art42p1Projection : LegalModel.EnumerationProjection art42p1Scope :=
  art42p1Mapping.statement .procedure "防汛指挥机构"
    (decode := art42p1Mapping.decodeExact
      "对河道、湖泊范围内阻碍行洪的障碍物，按照谁设障、谁清除的原则，责令限期清除；逾期不清除的，组织强行清除，所需费用由设障者承担"
      "对河道、湖泊范围内阻碍行洪的障碍物，按照谁设障、谁清除的原则，由防汛指挥机构责令限期清除；逾期不清除的，由防汛指挥机构组织强行清除，所需费用由设障者承担")

/-- 第42条第2款：紧急防汛期跨河工程设施紧急处置权限。 -/
@[legal_model, legal_non_action] inductive Art42p2Power where
  | disposeSevereCrossingObstacles
  deriving DecidableEq, Repr

@[legal_model] def art42p2Scope : LegalModel (List Art42p2Power) :=
  ⟨disposal.reading, [.disposeSevereCrossingObstacles]⟩

@[legal_model] def art42p2Mapping : LegalModel.EnumerationMapping art42p2Scope :=
  art42p2Scope.mapSingle "在紧急防汛期，国家防汛指挥机构或者其授权的流域、省、自治区、直辖市防汛指挥机构有权对壅水、阻水严重的桥梁、引道、码头和其他跨河工程设施作出紧急处置"

@[norm_projection] def art42p2Projection : LegalModel.EnumerationProjection art42p2Scope :=
  art42p2Mapping.statement .authority "国家防汛指挥机构或者其授权的流域、省、自治区、直辖市防汛指挥机构"
    (decode := art42p2Mapping.decodeWrapped "在紧急防汛期，国家防汛指挥机构或者其授权的流域、省、自治区、直辖市防汛指挥机构")
    (prerequisites := ["在紧急防汛期"])

/-- 第45条第1款：紧急防汛期调用物资人力、采取紧急措施与交通管制权限。 -/
@[legal_model, legal_non_action] inductive Art45p1Power where
  | mobilizeAndEmergencyMeasures
  deriving DecidableEq, Repr

@[legal_model] def art45p1Scope : LegalModel (List Art45p1Power) :=
  ⟨mobilization.reading, [.mobilizeAndEmergencyMeasures]⟩

@[legal_model] def art45p1Mapping : LegalModel.EnumerationMapping art45p1Scope :=
  art45p1Scope.mapSingle "在紧急防汛期，防汛指挥机构根据防汛抗洪的需要，有权在其管辖范围内调用物资、设备、交通运输工具和人力，决定采取取土占地、砍伐林木、清除阻水障碍物和其他必要的紧急措施；必要时，公安、交通等有关部门按照防汛指挥机构的决定，依法实施陆地和水面交通管制"

@[norm_projection] def art45p1Projection : LegalModel.EnumerationProjection art45p1Scope :=
  art45p1Mapping.statement .authority "防汛指挥机构"
    (decode := art45p1Mapping.decodeWrapped "在紧急防汛期，防汛指挥机构根据防汛抗洪的需要，")
    (prerequisites := ["在紧急防汛期"])

/-- 第45条第2款：汛期结束后调用财物归还、补偿及取土砍伐善后义务。 -/
@[legal_model, legal_non_action] inductive Art45p2Duty where
  | returnCompensateAndRestore
  deriving DecidableEq, Repr

@[legal_model] def art45p2Scope : LegalModel (List Art45p2Duty) :=
  ⟨propertyRule.reading, [.returnCompensateAndRestore]⟩

@[legal_model] def art45p2Mapping : LegalModel.EnumerationMapping art45p2Scope :=
  art45p2Scope.mapSingle "依照前款规定调用的物资、设备、交通运输工具等，在汛期结束后应当及时归还；造成损坏或者无法归还的，按照国务院有关规定给予适当补偿或者作其他处理。取土占地、砍伐林木的，在汛期结束后依法向有关部门补办手续；有关地方人民政府对取土后的土地组织复垦，对砍伐的林木组织补种"

@[norm_projection] def art45p2Projection : LegalModel.EnumerationProjection art45p2Scope :=
  art45p2Mapping.statement .duty "调用物资、设备、交通运输工具等的单位"
    (decode := art45p2Mapping.decodeWrapped "依照前款规定调用的物资、设备、交通运输工具等，")
    (proceduralTiming := some "汛期结束后")

end CnLaw.Semantics.FloodControl.Emergency
