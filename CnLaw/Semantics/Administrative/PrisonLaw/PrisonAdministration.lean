import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations

/-!
# 《中华人民共和国监狱法》狱政管理（第63–84、87–91条）

2026 年 4 月 30 日十四届全国人大常委会第二十二次会议修订，自 2026 年 11 月 1 日起施行
（全国目录 `cn_04_022`，官方文本锚点 `lexifina/china-law@8cfb75cfc5/法律/监狱法`）。

## 已建模条款与阅读导航
1. **第63–64条（分押分管与特殊群体照顾、女犯由女警直接管理）**：
   强制男犯/女犯、成年犯/未成年犯分开关押管理，并按八类维度实施分类管理分级处遇与动态调整；五类特殊群体照顾与女犯女警直接管理分别独立核验。
2. **第65–67条（约束性警械、驱逐/制服性警械与武器使用条件、立即停止、救治与录音录像）**：
   清晰区分约束性警械（三类法定情形）、驱逐性/制服性警械（须经警告无效）与武器使用（紧急情况 + 警告无效 + 非使用不能制止 + 及时报告）三层递进门槛，并衔接第67条限度、立即停止、伤情救治与全程录音录像义务。
3. **第68–71条（通信检查与特权免检信件、亲属及其他人员通话会见、辩护律师不被监听与其他律师会见、违规警告与终止）**：
   第68条互斥输出普通信件安全检查与致上级/监察/司法等国家机关信件免检；第70条独立锁定辩护律师会见不被监听。
4. **第72–81条（生活卫生设施、实物量生活标准、配发被服、钱物审批检查、风俗习惯照顾、监舍六标准、每日户外活动、基本医疗与社保接续、罪犯死亡通知与非正常死亡强制鉴定）**：
   第81条严格区分一般死亡（检察院有疑义可委托鉴定）与非正常死亡（检察院必须立即检验并委托司法鉴定机构鉴定）。
5. **第82–84条（日常考核与异议、八项奖励情形、十二项惩处情形与禁闭十五日以下上限及刑责衔接）**：
   第83条第（二）项要求查证属实；第84条第（五）项要求有劳动能力且经教育不改，第2款按第120条将禁闭期限锁定为1至15日（含15日，0日及16日以上否定）。
6. **第87–91条（解回办案省级批准、服刑期间故意犯罪从重处罚、狱内犯罪立案侦查移送、脱逃即时抓获与公安追捕、狱外侦查协助）**：
   补齐第四章全部未建模条款（第六节第85–86条由主分支既有 `Prison.Leave` 覆盖）。

## 共用计算口径与模型边界
- 全部事实前提采用三态 `FactStatus`，未知事实严格保持 `.undetermined`。
- 全部规则均给出覆盖全输入与全输出字段的全称成立与否定双向充要定理。
-/

namespace CnLaw.Semantics.Administrative.PrisonLaw.PrisonAdministration

open CnLaw CnLaw.Organization CnLaw.LegalModel

@[legal_auxiliary "三态析取肯定充要引理"]
private theorem or_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三态否定肯定充要引理"]
private theorem not_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三态合取否定充要引理"]
private theorem and_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三态否定之否定充要引理"]
private theorem not_negated_iff (a : FactStatus) :
    a.not = .negated ↔ a = .established := by
  cases a <;> decide

@[legal_auxiliary "三态布尔转换肯定充要引理"]
private theorem ofBool_established_iff (b : Bool) :
    FactStatus.ofBool b = .established ↔ b = true := by
  cases b <;> decide

@[legal_auxiliary "三态布尔转换否定充要引理"]
private theorem ofBool_negated_iff (b : Bool) :
    FactStatus.ofBool b = .negated ↔ b = false := by
  cases b <;> decide


/-! ## 第63条：性别与年龄分开关押、分类管理分级处遇及省级调监 -/

/-- 第63条核查输入。 -/
@[legal_model] structure Art63SegregationFacts where
  maleFemaleSeparated : FactStatus
  adultJuvenileSeparated : FactStatus
  classifiedAndGradedApplied : FactStatus
  timelyAdjustedOnChange : FactStatus
  detainingPrisonSetByProvincialAdmin : FactStatus
  deriving DecidableEq, Repr

/-- 第63条三输出：`(第1款性别年龄分押合规, 第2款分类分级管理及动态调整合规, 第3款省级确定调整关押监狱合规)`。 -/
@[legal_model] structure Art63SegregationResult where
  mandatorySegregationCompliant : FactStatus
  classifiedManagementCompliant : FactStatus
  provincialAssignmentCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第63条：男女犯与成年/未成年犯分开关押管理，分类分级处遇并及时调整，省级监狱管理机关确定或调整关押监狱。 -/
@[legal_model] def art63SegregationModel :
    LegalModel (Art63SegregationFacts → Art63SegregationResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 63) "1" "监狱对男犯和女犯、成年犯和未成年犯实行分开关押和管理。").literalModel
    "男女犯、成年与未成年犯必须分开关押管理；实行分别关押、分类管理、分级处遇并随改造表现变化及时调整；省级监狱管理机关确定或调整关押监狱。"
    "三款要求分别独立核验。"
    (fun f =>
      { mandatorySegregationCompliant := f.maleFemaleSeparated.and f.adultJuvenileSeparated
        classifiedManagementCompliant := f.classifiedAndGradedApplied.and f.timelyAdjustedOnChange
        provincialAssignmentCompliant := f.detainingPrisonSetByProvincialAdmin })
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 63) "2"
         "监狱根据罪犯的犯罪类型、刑罚种类、年龄、刑期、人身危险程度、改造表现、健康状况和改造需要等情况，对罪犯实行分别关押、分类管理、分级处遇，并根据罪犯的改造表现等情况变化，及时调整。")
         "第63条第2款规定分别关押、分类管理、分级处遇与动态调整。",
       .related (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 63) "3"
         "省、自治区、直辖市监狱管理机关根据改造需要，确定或者调整罪犯关押监狱。")
         "第63条第3款规定省级监狱管理机关确定或调整关押监狱。"])

theorem art63_segregation_iff (f : Art63SegregationFacts) :
    ((art63SegregationModel.expected f).mandatorySegregationCompliant = .established ↔
      f.maleFemaleSeparated = .established ∧ f.adultJuvenileSeparated = .established) ∧
    ((art63SegregationModel.expected f).mandatorySegregationCompliant = .negated ↔
      f.maleFemaleSeparated = .negated ∨ f.adultJuvenileSeparated = .negated) ∧
    ((art63SegregationModel.expected f).classifiedManagementCompliant = .established ↔
      f.classifiedAndGradedApplied = .established ∧ f.timelyAdjustedOnChange = .established) ∧
    ((art63SegregationModel.expected f).classifiedManagementCompliant = .negated ↔
      f.classifiedAndGradedApplied = .negated ∨ f.timelyAdjustedOnChange = .negated) ∧
    ((art63SegregationModel.expected f).provincialAssignmentCompliant = .established ↔
      f.detainingPrisonSetByProvincialAdmin = .established) ∧
    ((art63SegregationModel.expected f).provincialAssignmentCompliant = .negated ↔
      f.detainingPrisonSetByProvincialAdmin = .negated) := by
  rcases f with ⟨a, b, c, d, e⟩
  simp [art63SegregationModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, and_negated_iff]

/-! ## 第64条：五类特殊罪犯照顾与女犯由女性人民警察直接管理 -/

/-- 第64条第1款明列应当照顾生理心理特点的五类罪犯群体。 -/
@[legal_model, legal_non_action] inductive VulnerablePrisonerGroup where
  | juvenile
  | female
  | elderly
  | sick
  | disabled
  deriving DecidableEq, Repr

@[legal_model] def art64VulnerableGroups : LegalModel (List VulnerablePrisonerGroup) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 64) "1" "对未成年犯、女犯、老年犯、病犯、残疾犯的管理，应当照顾其生理、心理特点。").literalModel
    "未成年犯、女犯、老年犯、病犯、残疾犯管理须照顾生理与心理特点；女犯须由女性人民警察直接管理。"
    "两款义务并列核验。"
    [.juvenile, .female, .elderly, .sick, .disabled]
    (supporting := [.related (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 64) "2" "女犯由女性人民警察直接管理。")
      "第64条第2款强制女犯由女性人民警察直接管理。"])

@[legal_model] def art64VulnerableGroupsMap : EnumerationMapping art64VulnerableGroups :=
  art64VulnerableGroups.mapAtoms
    [("未成年犯", .juvenile), ("女犯", .female), ("老年犯", .elderly),
     ("病犯", .sick), ("残疾犯", .disabled)]

/-- 第64条核查输入。 -/
@[legal_model] structure Art64SpecialManagementFacts where
  group : VulnerablePrisonerGroup
  physiologicalAndPsychologicalCareGiven : FactStatus
  directlyManagedByFemalePolice : FactStatus
  deriving DecidableEq, Repr

/-- 第64条双输出：`(第1款特殊身心照顾合规, 第2款女犯女警直接管理合规)`。 -/
@[legal_model] structure Art64SpecialManagementResult where
  specialCareCompliant : FactStatus
  femaleDirectManagementCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第64条：五类群体须照顾生理心理特点；若属女犯群体，另强制由女性人民警察直接管理。 -/
@[legal_model] def art64SpecialManagementModel :
    LegalModel (Art64SpecialManagementFacts → Art64SpecialManagementResult) :=
  art64VulnerableGroups.withExpected
    (fun f =>
      { specialCareCompliant := f.physiologicalAndPsychologicalCareGiven
        femaleDirectManagementCompliant :=
          match f.group with
          | .female => f.directlyManagedByFemalePolice
          | _ => .established })

theorem art64_special_management_iff (f : Art64SpecialManagementFacts) :
    ((art64SpecialManagementModel.expected f).specialCareCompliant = .established ↔
      f.physiologicalAndPsychologicalCareGiven = .established) ∧
    ((art64SpecialManagementModel.expected f).specialCareCompliant = .negated ↔
      f.physiologicalAndPsychologicalCareGiven = .negated) ∧
    ((art64SpecialManagementModel.expected f).femaleDirectManagementCompliant = .established ↔
      f.group ≠ .female ∨ f.directlyManagedByFemalePolice = .established) ∧
    ((art64SpecialManagementModel.expected f).femaleDirectManagementCompliant = .negated ↔
      f.group = .female ∧ f.directlyManagedByFemalePolice = .negated) := by
  rcases f with ⟨g, c, fm⟩
  cases g <;> simp [art64SpecialManagementModel, LegalModel.withExpected]

/-! ## 第65条：约束性警械与驱逐性/制服性警械的分层使用条件 -/

/-- 第65条第1款明列使用约束性警械的三类法定情形。 -/
@[legal_model, legal_non_action] inductive RestrainingImplementGround where
  | externalEscortTask
  | riotEscapeAssaultSelfHarmRisk
  | seriousDisorderRequiringPrevention
  deriving DecidableEq, Repr

@[legal_model] def art65RestrainingGrounds : LegalModel (List RestrainingImplementGround) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 65) "1"
    "监狱人民警察遇有下列情形之一的，可以使用约束性警械：（一）执行离监就医、特许离监、转监等押解任务的；（二）有迹象表明罪犯可能实施暴动越狱、哄闹监狱和行凶、脱逃、自伤、自残、自杀等行为，或者需要防止其继续实施上述行为的；（三）罪犯严重违反管理规定，扰乱监管秩序，需要采取防范措施的。").literalModel
    "约束性警械适用于押解任务、暴动脱逃行凶自伤迹象/防止继续及严重违规扰乱秩序需防范三类情形；驱逐性、制服性警械须遇扰乱秩序行为且经警告无效并按规定使用。"
    "两类警械使用前提严格区分（后者强制要求经警告无效）。"
    [.externalEscortTask, .riotEscapeAssaultSelfHarmRisk, .seriousDisorderRequiringPrevention]
    (supporting := [.related (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 65) "2"
      "监狱人民警察遇有罪犯实施暴力、哄闹监狱、破坏监管和改造设备设施、擅离规定区域、抗拒或者阻碍监狱人民警察依法履职等扰乱正常监管秩序的行为，经警告无效的，可以按照规定使用驱逐性、制服性警械。")
      "第65条第2款规定驱逐性、制服性警械的警告前置要件。"])

@[legal_model] def art65RestrainingGroundsMap : EnumerationMapping art65RestrainingGrounds :=
  art65RestrainingGrounds.mapAtoms
    [("执行离监就医、特许离监、转监等押解任务的", .externalEscortTask),
     ("有迹象表明罪犯可能实施暴动越狱、哄闹监狱和行凶、脱逃、自伤、自残、自杀等行为，或者需要防止其继续实施上述行为的",
      .riotEscapeAssaultSelfHarmRisk),
     ("罪犯严重违反管理规定，扰乱监管秩序，需要采取防范措施的", .seriousDisorderRequiringPrevention)]

/-- 第65条警械使用核查输入。 -/
@[legal_model] structure Art65ImplementsFacts where
  isPrisonPolice : FactStatus
  restrainingGround : Option RestrainingImplementGround
  restrainingGroundOccurred : FactStatus
  orderDisruptingActOccurred : FactStatus
  warningIneffective : FactStatus
  compliesWithImplementRules : FactStatus
  deriving DecidableEq, Repr

/-- 第65条双输出：`(可以使用约束性警械, 可以使用驱逐性/制服性警械)`。 -/
@[legal_model] structure Art65ImplementsResult where
  mayUseRestrainingImplement : FactStatus
  mayUseDispersiveOrSubduingImplement : FactStatus
  deriving DecidableEq, Repr

/-- 第65条：分别核定约束性警械与驱逐性/制服性警械使用资格。 -/
@[legal_model] def art65ImplementsModel : LegalModel (Art65ImplementsFacts → Art65ImplementsResult) :=
  art65RestrainingGrounds.withExpected
    (fun f =>
      let groundOk : FactStatus :=
        match f.restrainingGround with
        | none => f.restrainingGroundOccurred.and .undetermined
        | some _ => f.restrainingGroundOccurred
      { mayUseRestrainingImplement := f.isPrisonPolice.and groundOk
        mayUseDispersiveOrSubduingImplement := FactStatus.all
          [f.isPrisonPolice, f.orderDisruptingActOccurred, f.warningIneffective, f.compliesWithImplementRules] })

theorem art65_implements_iff (f : Art65ImplementsFacts) :
    ((art65ImplementsModel.expected f).mayUseRestrainingImplement = .established ↔
      f.isPrisonPolice = .established ∧
      f.restrainingGround.isSome = true ∧
      f.restrainingGroundOccurred = .established) ∧
    ((art65ImplementsModel.expected f).mayUseRestrainingImplement = .negated ↔
      f.isPrisonPolice = .negated ∨ f.restrainingGroundOccurred = .negated) ∧
    ((art65ImplementsModel.expected f).mayUseDispersiveOrSubduingImplement = .established ↔
      f.isPrisonPolice = .established ∧
      f.orderDisruptingActOccurred = .established ∧
      f.warningIneffective = .established ∧
      f.compliesWithImplementRules = .established) ∧
    ((art65ImplementsModel.expected f).mayUseDispersiveOrSubduingImplement = .negated ↔
      f.isPrisonPolice = .negated ∨
      f.orderDisruptingActOccurred = .negated ∨
      f.warningIneffective = .negated ∨
      f.compliesWithImplementRules = .negated) := by
  rcases f with ⟨pol, rg, rgo, act, warn, rul⟩
  cases rg with
  | none =>
    simp [art65ImplementsModel, LegalModel.withExpected, FactStatus.all,
      FactStatus.and_eq_established_iff, and_negated_iff]
  | some g =>
    cases g <;>
      simp [art65ImplementsModel, LegalModel.withExpected, FactStatus.all,
        FactStatus.and_eq_established_iff, and_negated_iff]

/-! ## 第66条：武器使用的最后手段门槛与使用后及时报告义务 -/

/-- 第66条第1款明列可以使用武器的两类执勤人员。 -/
@[legal_model, legal_non_action] inductive WeaponAuthorizedPersonnel where
  | prisonPolice
  | armedPoliceOnDuty
  deriving DecidableEq, Repr

@[legal_model] def art66WeaponPersonnel : LegalModel (List WeaponAuthorizedPersonnel) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 66) "1"
    "监狱人民警察和人民武装警察部队的执勤人员遇有罪犯暴乱、脱逃、拒捕、行凶、抢夺武器或者实施其他暴力行为的紧急情况，经警告无效，非使用武器不能制止的，按照国家有关规定，可以使用武器。").literalModel
    "监狱人民警察及武警执勤人员遇紧急暴力情况，须同时满足经警告无效、非使用武器不能制止并按国家规定方可使用武器；使用武器人员须按规定及时报告。"
    "缺“警告无效”或“非使用武器不能制止”任一要件即否定使用武器资格。"
    [.prisonPolice, .armedPoliceOnDuty]
    (supporting := [.related (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 66) "2" "使用武器的人员，应当按照国家有关规定及时报告情况。")
      "第66条第2款规定使用武器后及时报告义务。"])

@[legal_model] def art66WeaponPersonnelMap : EnumerationMapping art66WeaponPersonnel :=
  art66WeaponPersonnel.mapAtoms
    [("监狱人民警察", .prisonPolice), ("人民武装警察部队的执勤人员", .armedPoliceOnDuty)]

/-- 第66条核查输入。 -/
@[legal_model] structure Art66WeaponsFacts where
  personnel : Option WeaponAuthorizedPersonnel
  emergencyViolentSituation : FactStatus
  warningIneffective : FactStatus
  cannotStopWithoutWeapons : FactStatus
  compliesWithStateWeaponRules : FactStatus
  weaponUsed : FactStatus
  deriving DecidableEq, Repr

/-- 第66条双输出：`(第1款可以依法使用武器, 第2款应当按规定及时报告情况)`。 -/
@[legal_model] structure Art66WeaponsResult where
  mayUseWeapon : FactStatus
  timelyReportRequired : FactStatus
  deriving DecidableEq, Repr

/-- 第66条：武器使用五要件（主体、紧急暴力、警告无效、最后手段必要性、国家规定）及使用后报告义务。 -/
@[legal_model] def art66WeaponsModel : LegalModel (Art66WeaponsFacts → Art66WeaponsResult) :=
  art66WeaponPersonnel.withExpected
    (fun f =>
      let perOk : FactStatus := match f.personnel with | none => .undetermined | some _ => .established
      { mayUseWeapon := FactStatus.all
          [perOk, f.emergencyViolentSituation, f.warningIneffective,
           f.cannotStopWithoutWeapons, f.compliesWithStateWeaponRules]
        timelyReportRequired := f.weaponUsed })

theorem art66_weapons_iff (f : Art66WeaponsFacts) :
    ((art66WeaponsModel.expected f).mayUseWeapon = .established ↔
      f.personnel.isSome = true ∧
      f.emergencyViolentSituation = .established ∧
      f.warningIneffective = .established ∧
      f.cannotStopWithoutWeapons = .established ∧
      f.compliesWithStateWeaponRules = .established) ∧
    ((art66WeaponsModel.expected f).mayUseWeapon = .negated ↔
      f.emergencyViolentSituation = .negated ∨
      f.warningIneffective = .negated ∨
      f.cannotStopWithoutWeapons = .negated ∨
      f.compliesWithStateWeaponRules = .negated) ∧
    ((art66WeaponsModel.expected f).timelyReportRequired = .established ↔
      f.weaponUsed = .established) ∧
    ((art66WeaponsModel.expected f).timelyReportRequired = .negated ↔
      f.weaponUsed = .negated) := by
  rcases f with ⟨per, em, warn, nec, rul, used⟩
  cases per with
  | none =>
    simp [art66WeaponsModel, LegalModel.withExpected, FactStatus.all,
      FactStatus.and_eq_established_iff, and_negated_iff]
  | some p =>
    cases p <;>
      simp [art66WeaponsModel, LegalModel.withExpected, FactStatus.all,
        FactStatus.and_eq_established_iff, and_negated_iff]

/-! ## 第67条：警械武器使用限度、立即停止、伤情救治与全程录音录像 -/

/-- 第67条核查输入。 -/
@[legal_model] structure Art67LimitAndRecordFacts where
  usedImplementOrWeapon : FactStatus
  art65Or66SituationDisappeared : FactStatus
  unsuitableForContinuedRestraint : FactStatus
  causedBodilyInjury : FactStatus
  deriving DecidableEq, Repr

/-- 第67条三输出：`(应当立即停止使用, 应当及时予以救治, 应当按规定录音录像)`。 -/
@[legal_model] structure Art67LimitAndRecordResult where
  mustImmediatelyCease : FactStatus
  timelyMedicalAidRequired : FactStatus
  audioVideoRecordingRequired : FactStatus
  deriving DecidableEq, Repr

/-- 第67条：法定情形消失或不适宜继续约束控制须立即停止；致身体损伤须及时救治；使用警械武器须按规定录音录像。 -/
@[legal_model] def art67LimitAndRecordModel :
    LegalModel (Art67LimitAndRecordFacts → Art67LimitAndRecordResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 67) "1"
    "监狱人民警察使用警械、武器，应当以制止罪犯实施本法第六十五条、第六十六条行为为限度；本法第六十五条、第六十六条所列情形消失或者发现罪犯不适宜继续被约束控制的，应当立即停止使用。造成罪犯身体损伤的，应当及时予以救治。").literalModel
    "使用警械武器须以制止第65、66条行为为限度；情形消失或不适宜继续约束控制任一成立即须立即停止；致伤须及时救治；全程须按规定录音录像。"
    "三项义务均以实际使用警械或武器为前提。"
    (fun f =>
      { mustImmediatelyCease := f.usedImplementOrWeapon.and
          (f.art65Or66SituationDisappeared.or f.unsuitableForContinuedRestraint)
        timelyMedicalAidRequired := f.usedImplementOrWeapon.and f.causedBodilyInjury
        audioVideoRecordingRequired := f.usedImplementOrWeapon })
    (supporting := [.related (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 67) "2" "监狱人民警察使用警械、武器，应当按照规定录音录像。")
      "第67条第2款规定使用警械、武器应当按规定录音录像。"])

theorem art67_limit_and_record_iff (f : Art67LimitAndRecordFacts) :
    ((art67LimitAndRecordModel.expected f).mustImmediatelyCease = .established ↔
      f.usedImplementOrWeapon = .established ∧
      (f.art65Or66SituationDisappeared = .established ∨ f.unsuitableForContinuedRestraint = .established)) ∧
    ((art67LimitAndRecordModel.expected f).mustImmediatelyCease = .negated ↔
      f.usedImplementOrWeapon = .negated ∨
      (f.art65Or66SituationDisappeared = .negated ∧ f.unsuitableForContinuedRestraint = .negated)) ∧
    ((art67LimitAndRecordModel.expected f).timelyMedicalAidRequired = .established ↔
      f.usedImplementOrWeapon = .established ∧ f.causedBodilyInjury = .established) ∧
    ((art67LimitAndRecordModel.expected f).timelyMedicalAidRequired = .negated ↔
      f.usedImplementOrWeapon = .negated ∨ f.causedBodilyInjury = .negated) ∧
    ((art67LimitAndRecordModel.expected f).audioVideoRecordingRequired = .established ↔
      f.usedImplementOrWeapon = .established) ∧
    ((art67LimitAndRecordModel.expected f).audioVideoRecordingRequired = .negated ↔
      f.usedImplementOrWeapon = .negated) := by
  rcases f with ⟨u, dis, uns, inj⟩
  simp [art67LimitAndRecordModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, and_negated_iff,
    or_established_iff, FactStatus.or_eq_negated_iff]

/-! ## 第68条：通信权、安全检查扣留与致上级及监察司法机关信件免检 -/

/-- 第68条第3款明列不受检查信件的收件机关类别。 -/
@[legal_model, legal_non_action] inductive PrivilegedMailRecipient where
  | prisonSuperiorOrgan
  | supervisoryOrgan
  | judicialOrStateOrgan
  deriving DecidableEq, Repr

@[legal_model] def art68PrivilegedRecipients : LegalModel (List PrivilegedMailRecipient) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 68) "3" "罪犯写给监狱的上级机关和监察、司法等国家机关的信件，不受检查。").literalModel
    "罪犯写给监狱上级机关、监察机关、司法机关等国家机关的信件绝对不受检查；其余普通来往信件经安全检查，发现涉嫌危害国家安全或犯罪活动时应当扣留并依法处理。"
    "检查权与免检权严格互斥。"
    [.prisonSuperiorOrgan, .supervisoryOrgan, .judicialOrStateOrgan]
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 68) "1" "监狱应当依法保障罪犯的通信权利。")
         "第68条第1款保障通信权利。",
       .related (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 68) "2"
         "罪犯在服刑期间可以与他人通信，但是来往信件应当经过安全检查。发现涉嫌危害国家安全或者犯罪活动的信件，应当扣留并依法作出处理。")
         "第68条第2款规定普通信件安全检查与涉危安/犯罪扣留处理。"])

@[legal_model] def art68PrivilegedRecipientsMap : EnumerationMapping art68PrivilegedRecipients :=
  art68PrivilegedRecipients.mapAtoms
    [("监狱的上级机关", .prisonSuperiorOrgan), ("监察", .supervisoryOrgan),
     ("司法等国家机关", .judicialOrStateOrgan)]

/-- 第68条核查输入。 -/
@[legal_model] structure Art68CorrespondenceFacts where
  sentToPrivilegedOrgan : FactStatus
  suspectedEndangeringNationalSecurity : FactStatus
  suspectedCriminalActivity : FactStatus
  deriving DecidableEq, Repr

/-- 第68条三输出：`(应当接受安全检查, 免受检查, 应当扣留并依法处理)`。 -/
@[legal_model] structure Art68CorrespondenceResult where
  subjectToSecurityInspection : FactStatus
  exemptFromInspection : FactStatus
  mustDetainAndHandle : FactStatus
  deriving DecidableEq, Repr

/-- 第68条：致上级/监察/司法等国家机关信件免检；普通来往信件经安全检查，涉危安或犯罪活动须扣留处理。 -/
@[legal_model] def art68CorrespondenceModel :
    LegalModel (Art68CorrespondenceFacts → Art68CorrespondenceResult) :=
  art68PrivilegedRecipients.withExpected
    (fun f =>
      { subjectToSecurityInspection := f.sentToPrivilegedOrgan.not
        exemptFromInspection := f.sentToPrivilegedOrgan
        mustDetainAndHandle := f.sentToPrivilegedOrgan.not.and
          (f.suspectedEndangeringNationalSecurity.or f.suspectedCriminalActivity) })

theorem art68_correspondence_iff (f : Art68CorrespondenceFacts) :
    ((art68CorrespondenceModel.expected f).subjectToSecurityInspection = .established ↔
      f.sentToPrivilegedOrgan = .negated) ∧
    ((art68CorrespondenceModel.expected f).subjectToSecurityInspection = .negated ↔
      f.sentToPrivilegedOrgan = .established) ∧
    ((art68CorrespondenceModel.expected f).exemptFromInspection = .established ↔
      f.sentToPrivilegedOrgan = .established) ∧
    ((art68CorrespondenceModel.expected f).exemptFromInspection = .negated ↔
      f.sentToPrivilegedOrgan = .negated) ∧
    ((art68CorrespondenceModel.expected f).mustDetainAndHandle = .established ↔
      f.sentToPrivilegedOrgan = .negated ∧
      (f.suspectedEndangeringNationalSecurity = .established ∨ f.suspectedCriminalActivity = .established)) ∧
    ((art68CorrespondenceModel.expected f).mustDetainAndHandle = .negated ↔
      f.sentToPrivilegedOrgan = .established ∨
      (f.suspectedEndangeringNationalSecurity = .negated ∧ f.suspectedCriminalActivity = .negated)) ∧
    ¬ ((art68CorrespondenceModel.expected f).subjectToSecurityInspection = .established ∧
       (art68CorrespondenceModel.expected f).exemptFromInspection = .established) := by
  rcases f with ⟨p, ns, cr⟩
  cases p <;> cases ns <;> cases cr <;> decide

/-! ## 第69条：通话、会见对象分轨与视频会见安排 -/

/-- 第69条核查输入。 -/
@[legal_model] structure Art69VisitAndCallFacts where
  isRelativeOrGuardian : FactStatus
  compliesWithVisitRules : FactStatus
  beneficialToReform : FactStatus
  approvedByPrison : FactStatus
  videoVisitPerRules : FactStatus
  deriving DecidableEq, Repr

/-- 第69条双输出：`(可以通话或会见, 可以增加安排视频会见)`。 -/
@[legal_model] structure Art69VisitAndCallResult where
  callOrVisitPermitted : FactStatus
  videoVisitPermitted : FactStatus
  deriving DecidableEq, Repr

/-- 第69条：亲属监护人依规通话会见；其他人员须有利于改造且经监狱批准；并可依规增加安排视频会见。 -/
@[legal_model] def art69VisitAndCallModel : LegalModel (Art69VisitAndCallFacts → Art69VisitAndCallResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 69) "1"
    "罪犯在监狱服刑期间，按照规定，可以与亲属、监护人通话、会见；与其他人员通话、会见有利于罪犯改造的，经监狱批准也可以通话、会见。").literalModel
    "与亲属监护人按规定可通话会见；与其他人员须同时满足有利于罪犯改造与经监狱批准；监狱可按规定增加安排视频会见。"
    "亲属监护人与其他人员两分支任一成立即可准许通话会见。"
    (fun f =>
      let relTrack := f.isRelativeOrGuardian.and f.compliesWithVisitRules
      let otherTrack := FactStatus.all [f.isRelativeOrGuardian.not, f.beneficialToReform, f.approvedByPrison]
      { callOrVisitPermitted := relTrack.or otherTrack
        videoVisitPermitted := f.videoVisitPerRules })
    (supporting := [.related (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 69) "2"
      "监狱应当根据罪犯的改造需要、处遇分级等合理安排罪犯通话、会见的次数与时间。监狱还可以按照规定增加安排罪犯进行视频会见。")
      "第69条第2款规定合理安排次数时间与增加安排视频会见。"])

theorem art69_visit_and_call_iff (f : Art69VisitAndCallFacts) :
    ((art69VisitAndCallModel.expected f).callOrVisitPermitted = .established ↔
      (f.isRelativeOrGuardian = .established ∧ f.compliesWithVisitRules = .established) ∨
      (f.isRelativeOrGuardian = .negated ∧ f.beneficialToReform = .established ∧ f.approvedByPrison = .established)) ∧
    ((art69VisitAndCallModel.expected f).callOrVisitPermitted = .negated ↔
      (f.isRelativeOrGuardian = .negated ∨ f.compliesWithVisitRules = .negated) ∧
      (f.isRelativeOrGuardian = .established ∨ f.beneficialToReform = .negated ∨ f.approvedByPrison = .negated)) ∧
    ((art69VisitAndCallModel.expected f).videoVisitPermitted = .established ↔
      f.videoVisitPerRules = .established) ∧
    ((art69VisitAndCallModel.expected f).videoVisitPermitted = .negated ↔
      f.videoVisitPerRules = .negated) := by
  rcases f with ⟨r, cr, ben, app, vid⟩
  cases r <;> cases cr <;> cases ben <;> cases app <;> cases vid <;> decide

/-! ## 第70条：律师会见权与辩护律师会见不被监听 -/

/-- 第70条核查输入。 -/
@[legal_model] structure Art70LawyerVisitFacts where
  retainedByPrisonerAgentOrRelative : FactStatus
  assignedByLegalAid : FactStatus
  isDefenseLawyer : FactStatus
  otherCaseLawyerNeedsEvidence : FactStatus
  deriving DecidableEq, Repr

/-- 第70条双输出：`(律师可以会见罪犯, 会见时禁止监听)`。 -/
@[legal_model] structure Art70LawyerVisitResult where
  lawyerVisitPermitted : FactStatus
  monitoringProhibited : FactStatus
  deriving DecidableEq, Repr

/-- 第70条：委托/法援律师及其他案件调查取证律师均可会见；与辩护律师会见严格不被监听。 -/
@[legal_model] def art70LawyerVisitModel : LegalModel (Art70LawyerVisitFacts → Art70LawyerVisitResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 70) "1"
    "罪犯在监狱服刑期间可以与本人及其法定代理人、近亲属委托或者法律援助机构指派的律师会见。罪犯与其辩护律师会见时不被监听。").literalModel
    "本人/法定代理人/近亲属委托律师、法援指派律师及其他案件调查取证律师均可会见罪犯；与辩护律师会见时严格不被监听。"
    "非辩护律师会见是否适用监听限制，不据此条直接推出，本条仅明确辩护律师不被监听。"
    (fun f =>
      let ownLawyer := f.retainedByPrisonerAgentOrRelative.or f.assignedByLegalAid
      { lawyerVisitPermitted := ownLawyer.or f.otherCaseLawyerNeedsEvidence
        monitoringProhibited := ownLawyer.and f.isDefenseLawyer })
    (supporting := [.related (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 70) "2" "其他案件的律师需要向罪犯调查取证的，可以会见罪犯。")
      "第70条第2款规定其他案件律师调查取证会见权。"])

theorem art70_lawyer_visit_iff (f : Art70LawyerVisitFacts) :
    ((art70LawyerVisitModel.expected f).lawyerVisitPermitted = .established ↔
      f.retainedByPrisonerAgentOrRelative = .established ∨
      f.assignedByLegalAid = .established ∨
      f.otherCaseLawyerNeedsEvidence = .established) ∧
    ((art70LawyerVisitModel.expected f).lawyerVisitPermitted = .negated ↔
      f.retainedByPrisonerAgentOrRelative = .negated ∧
      f.assignedByLegalAid = .negated ∧
      f.otherCaseLawyerNeedsEvidence = .negated) ∧
    ((art70LawyerVisitModel.expected f).monitoringProhibited = .established ↔
      (f.retainedByPrisonerAgentOrRelative = .established ∨ f.assignedByLegalAid = .established) ∧
      f.isDefenseLawyer = .established) ∧
    ((art70LawyerVisitModel.expected f).monitoringProhibited = .negated ↔
      (f.retainedByPrisonerAgentOrRelative = .negated ∧ f.assignedByLegalAid = .negated) ∨
      f.isDefenseLawyer = .negated) := by
  rcases f with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-! ## 第71条：通话会见违规之制止警告与强制终止 -/

/-- 第71条核查输入。 -/
@[legal_model] structure Art71VisitViolationFacts where
  violatingActDuringCallOrVisit : FactStatus
  ignoresDissuasion : FactStatus
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第71条双输出：`(应当立即制止并给予警告, 应当终止通话或会见)`。 -/
@[legal_model] structure Art71VisitViolationResult where
  stopAndWarnRequired : FactStatus
  terminateCallOrVisitRequired : FactStatus
  deriving DecidableEq, Repr

/-- 第71条：违规即须制止警告；不听劝阻或情节严重任一成立即须终止通话会见。 -/
@[legal_model] def art71VisitViolationModel :
    LegalModel (Art71VisitViolationFacts → Art71VisitViolationResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 71) "1"
    "通话、会见过程中有违反规定行为的，监狱人民警察应当立即制止、给予警告，不听劝阻或者情节严重的，监狱人民警察应当终止通话、会见。").literalModel
    "通话会见中出现违规行为须立即制止并警告；不听劝阻或情节严重的须终止通话、会见。"
    "两级处置清晰分层。"
    (fun f =>
      { stopAndWarnRequired := f.violatingActDuringCallOrVisit
        terminateCallOrVisitRequired := f.violatingActDuringCallOrVisit.and
          (f.ignoresDissuasion.or f.seriousCircumstances) })

theorem art71_visit_violation_iff (f : Art71VisitViolationFacts) :
    ((art71VisitViolationModel.expected f).stopAndWarnRequired = .established ↔
      f.violatingActDuringCallOrVisit = .established) ∧
    ((art71VisitViolationModel.expected f).stopAndWarnRequired = .negated ↔
      f.violatingActDuringCallOrVisit = .negated) ∧
    ((art71VisitViolationModel.expected f).terminateCallOrVisitRequired = .established ↔
      f.violatingActDuringCallOrVisit = .established ∧
      (f.ignoresDissuasion = .established ∨ f.seriousCircumstances = .established)) ∧
    ((art71VisitViolationModel.expected f).terminateCallOrVisitRequired = .negated ↔
      f.violatingActDuringCallOrVisit = .negated ∨
      (f.ignoresDissuasion = .negated ∧ f.seriousCircumstances = .negated)) := by
  rcases f with ⟨v, ig, sr⟩
  simp [art71VisitViolationModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, and_negated_iff,
    or_established_iff, FactStatus.or_eq_negated_iff]

/-! ## 第72–76条：医疗生活卫生制度、实物量标准、统一配发、钱物审批检查与风俗习惯照顾 -/

/-- 第72条核查输入。 -/
@[legal_model] structure Art72FacilitiesFacts where
  medicalInstitutionEstablished : FactStatus
  livingAndSanitationFacilitiesEstablished : FactStatus
  livingAndSanitationSystemEstablished : FactStatus
  deriving DecidableEq, Repr

/-- 第72条：监狱应当设立医疗机构和生活卫生设施，建立罪犯生活卫生制度。 -/
@[legal_model] def art72FacilitiesModel : LegalModel (Art72FacilitiesFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 72) "1" "监狱应当设立医疗机构和生活、卫生设施，建立罪犯生活、卫生制度。").literalModel
    "医疗机构、生活卫生设施与生活卫生制度三项均须设立健全。"
    "基础保障设置义务。"
    (fun f => FactStatus.all
      [f.medicalInstitutionEstablished, f.livingAndSanitationFacilitiesEstablished,
       f.livingAndSanitationSystemEstablished])

theorem art72_facilities_iff (f : Art72FacilitiesFacts) :
    (art72FacilitiesModel.expected f = .established ↔
      f.medicalInstitutionEstablished = .established ∧
      f.livingAndSanitationFacilitiesEstablished = .established ∧
      f.livingAndSanitationSystemEstablished = .established) ∧
    (art72FacilitiesModel.expected f = .negated ↔
      f.medicalInstitutionEstablished = .negated ∨
      f.livingAndSanitationFacilitiesEstablished = .negated ∨
      f.livingAndSanitationSystemEstablished = .negated) := by
  rcases f with ⟨a, b, c⟩
  simp [art72FacilitiesModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, and_negated_iff]

/-- 第73条核查输入。 -/
@[legal_model] structure Art73LivingStandardFacts where
  calculatedByPhysicalQuantity : FactStatus
  prescribedByState : FactStatus
  deriving DecidableEq, Repr

/-- 第73条：罪犯的生活标准按实物量计算，由国家规定。 -/
@[legal_model] def art73LivingStandardModel : LegalModel (Art73LivingStandardFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 73) "1" "罪犯的生活标准按实物量计算，由国家规定。").literalModel
    "罪犯生活标准须按实物量计算且依国家规定执行。"
    "具体实物量定额由国家标准另核。"
    (fun f => f.calculatedByPhysicalQuantity.and f.prescribedByState)

theorem art73_living_standard_iff (f : Art73LivingStandardFacts) :
    (art73LivingStandardModel.expected f = .established ↔
      f.calculatedByPhysicalQuantity = .established ∧ f.prescribedByState = .established) ∧
    (art73LivingStandardModel.expected f = .negated ↔
      f.calculatedByPhysicalQuantity = .negated ∨ f.prescribedByState = .negated) := by
  rcases f with ⟨a, b⟩
  simp [art73LivingStandardModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, and_negated_iff]

/-- 第74条核查输入。 -/
@[legal_model] structure Art74BeddingSupplyFacts where
  beddingAndClothingUniformlyIssued : FactStatus
  necessaryDailySuppliesUniformlyIssued : FactStatus
  deriving DecidableEq, Repr

/-- 第74条：罪犯的被服和必要的生活用品由监狱统一配发。 -/
@[legal_model] def art74BeddingSupplyModel : LegalModel (Art74BeddingSupplyFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 74) "1" "罪犯的被服和必要的生活用品由监狱统一配发。").literalModel
    "被服与必要生活用品均须由监狱统一配发。"
    "基础配发义务。"
    (fun f => f.beddingAndClothingUniformlyIssued.and f.necessaryDailySuppliesUniformlyIssued)

theorem art74_bedding_supply_iff (f : Art74BeddingSupplyFacts) :
    (art74BeddingSupplyModel.expected f = .established ↔
      f.beddingAndClothingUniformlyIssued = .established ∧ f.necessaryDailySuppliesUniformlyIssued = .established) ∧
    (art74BeddingSupplyModel.expected f = .negated ↔
      f.beddingAndClothingUniformlyIssued = .negated ∨ f.necessaryDailySuppliesUniformlyIssued = .negated) := by
  rcases f with ⟨a, b⟩
  simp [art74BeddingSupplyModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, and_negated_iff]

/-- 第75条核查输入。 -/
@[legal_model] structure Art75ParcelMoneyFacts where
  receivesItemsOrMoney : FactStatus
  approvedByPrison : FactStatus
  inspectedByPrison : FactStatus
  deriving DecidableEq, Repr

/-- 第75条：罪犯收取物品和钱款须同时经监狱批准与检查。 -/
@[legal_model] def art75ParcelMoneyModel : LegalModel (Art75ParcelMoneyFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 75) "1" "罪犯收取物品和钱款，应当经监狱批准、检查。").literalModel
    "罪犯收取物品和钱款必须同时履行监狱批准与检查两项程序，缺一不合规定。"
    "非收取物品钱款情形不触发本条程序。"
    (fun f => f.receivesItemsOrMoney.not.or (f.approvedByPrison.and f.inspectedByPrison))

theorem art75_parcel_money_iff (f : Art75ParcelMoneyFacts) :
    (art75ParcelMoneyModel.expected f = .established ↔
      f.receivesItemsOrMoney = .negated ∨
      (f.approvedByPrison = .established ∧ f.inspectedByPrison = .established)) ∧
    (art75ParcelMoneyModel.expected f = .negated ↔
      f.receivesItemsOrMoney = .established ∧
      (f.approvedByPrison = .negated ∨ f.inspectedByPrison = .negated)) := by
  rcases f with ⟨r, a, i⟩
  cases r <;> cases a <;> cases i <;> decide

/-- 第76条核查输入。 -/
@[legal_model] structure Art76CustomsCareFacts where
  hasCustomLinkedSpecialLivingHabit : FactStatus
  accommodatedPerActualConditions : FactStatus
  deriving DecidableEq, Repr

/-- 第76条：对罪犯与特定风俗习惯有关的特殊生活习惯，应当根据实际情况予以照顾。 -/
@[legal_model] def art76CustomsCareModel : LegalModel (Art76CustomsCareFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 76) "1" "对罪犯与特定风俗习惯有关的特殊生活习惯，应当根据实际情况予以照顾。").literalModel
    "存在与特定风俗习惯有关的特殊生活习惯时，监狱应当结合实际情况予以照顾。"
    "无此类特殊生活习惯时不触发本条特别照顾义务。"
    (fun f => f.hasCustomLinkedSpecialLivingHabit.not.or f.accommodatedPerActualConditions)

theorem art76_customs_care_iff (f : Art76CustomsCareFacts) :
    (art76CustomsCareModel.expected f = .established ↔
      f.hasCustomLinkedSpecialLivingHabit = .negated ∨ f.accommodatedPerActualConditions = .established) ∧
    (art76CustomsCareModel.expected f = .negated ↔
      f.hasCustomLinkedSpecialLivingHabit = .established ∧ f.accommodatedPerActualConditions = .negated) := by
  rcases f with ⟨a, b⟩
  cases a <;> cases b <;> decide

/-! ## 第77–80条：监舍六项条件、每日户外活动、基本医疗与社保接续 -/

/-- 第77条明列的监舍六项强制条件。 -/
@[legal_model, legal_non_action] inductive DormitoryStandard where
  | sturdy
  | ventilated
  | wellLit
  | clean
  | warm
  | heatProof
  deriving DecidableEq, Repr

@[legal_model] def art77DormitoryStandards : LegalModel (List DormitoryStandard) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 77) "1" "罪犯居住的监舍应当符合坚固、通风、透光、清洁、保暖、防暑的要求。").literalModel
    "监舍须同时满足坚固、通风、透光、清洁、保暖、防暑六项法定要求。"
    "缺任一项即不符合第77条要求。"
    [.sturdy, .ventilated, .wellLit, .clean, .warm, .heatProof]

@[legal_model] def art77DormitoryStandardsMap : EnumerationMapping art77DormitoryStandards :=
  art77DormitoryStandards.mapAtoms
    [("坚固", .sturdy), ("通风", .ventilated), ("透光", .wellLit),
     ("清洁", .clean), ("保暖", .warm), ("防暑", .heatProof)]

/-- 第77条监舍六标准核查输入。 -/
@[legal_model] structure Art77DormitoryFacts where
  sturdy : FactStatus
  ventilated : FactStatus
  wellLit : FactStatus
  clean : FactStatus
  warm : FactStatus
  heatProof : FactStatus
  deriving DecidableEq, Repr

/-- 第77条：六项监舍物理与卫生条件须全部达标。 -/
@[legal_model] def art77DormitoryModel : LegalModel (Art77DormitoryFacts → FactStatus) :=
  art77DormitoryStandards.withExpected
    (fun f => FactStatus.all [f.sturdy, f.ventilated, f.wellLit, f.clean, f.warm, f.heatProof])

theorem art77_dormitory_iff (f : Art77DormitoryFacts) :
    (art77DormitoryModel.expected f = .established ↔
      f.sturdy = .established ∧ f.ventilated = .established ∧ f.wellLit = .established ∧
      f.clean = .established ∧ f.warm = .established ∧ f.heatProof = .established) ∧
    (art77DormitoryModel.expected f = .negated ↔
      f.sturdy = .negated ∨ f.ventilated = .negated ∨ f.wellLit = .negated ∨
      f.clean = .negated ∨ f.warm = .negated ∨ f.heatProof = .negated) := by
  rcases f with ⟨a, b, c, d, e, g⟩
  simp [art77DormitoryModel, LegalModel.withExpected, FactStatus.all,
    FactStatus.and_eq_established_iff, and_negated_iff]

/-- 第78条核查输入。 -/
@[legal_model] structure Art78OutdoorActivityFacts where
  weatherPermits : FactStatus
  appropriateDailyOutdoorTimeGuaranteed : FactStatus
  deriving DecidableEq, Repr

/-- 第78条双输出：`(触发每日户外活动保障义务, 保障履行合规)`。 -/
@[legal_model] structure Art78OutdoorActivityResult where
  outdoorActivityRequired : FactStatus
  outdoorActivityCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第78条：天气条件允许时，监狱应当保证罪犯每日适当的户外活动时间。 -/
@[legal_model] def art78OutdoorActivityModel :
    LegalModel (Art78OutdoorActivityFacts → Art78OutdoorActivityResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 78) "1" "在天气条件允许的情况下，监狱应当保证罪犯每日适当的户外活动时间。").literalModel
    "天气条件允许触发每日适当户外活动保障义务；天气不允许时不强加户外活动要求。"
    "适当户外时长由配套监规另核。"
    (fun f =>
      { outdoorActivityRequired := f.weatherPermits
        outdoorActivityCompliant := f.weatherPermits.not.or f.appropriateDailyOutdoorTimeGuaranteed })

theorem art78_outdoor_activity_iff (f : Art78OutdoorActivityFacts) :
    ((art78OutdoorActivityModel.expected f).outdoorActivityRequired = .established ↔
      f.weatherPermits = .established) ∧
    ((art78OutdoorActivityModel.expected f).outdoorActivityRequired = .negated ↔
      f.weatherPermits = .negated) ∧
    ((art78OutdoorActivityModel.expected f).outdoorActivityCompliant = .established ↔
      f.weatherPermits = .negated ∨ f.appropriateDailyOutdoorTimeGuaranteed = .established) ∧
    ((art78OutdoorActivityModel.expected f).outdoorActivityCompliant = .negated ↔
      f.weatherPermits = .established ∧ f.appropriateDailyOutdoorTimeGuaranteed = .negated) := by
  rcases f with ⟨w, g⟩
  cases w <;> cases g <;> decide

/-- 第79条核查输入。 -/
@[legal_model] structure Art79BasicMedicalFacts where
  drugServiceConsumablesMatchLocalInsurance : FactStatus
  diseaseControlAndHealthInLocalPlan : FactStatus
  deriving DecidableEq, Repr

/-- 第79条双输出：`(第1款基本医疗三目录参照当地医保, 第2款疾控与医疗卫生纳入地方规划)`。 -/
@[legal_model] structure Art79BasicMedicalResult where
  basicMedicalCatalogAligned : FactStatus
  includedInLocalPlanning : FactStatus
  deriving DecidableEq, Repr

/-- 第79条：罪犯基本医疗三目录参照当地基本医保规定，疾控与医疗卫生列入所在地区规划。 -/
@[legal_model] def art79BasicMedicalModel :
    LegalModel (Art79BasicMedicalFacts → Art79BasicMedicalResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 79) "1"
    "国家保障罪犯基本医疗。罪犯基本医疗的药品目录、医疗服务项目目录和医用耗材目录参照当地基本医疗保险有关规定执行。").literalModel
    "罪犯基本医疗的药品、医疗服务项目及医用耗材三目录参照当地基本医保规定执行，疾控与医疗卫生列入监狱所在地区规划。"
    "两款义务独立核查。"
    (fun f =>
      { basicMedicalCatalogAligned := f.drugServiceConsumablesMatchLocalInsurance
        includedInLocalPlanning := f.diseaseControlAndHealthInLocalPlan })
    (supporting := [.related (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 79) "2" "监狱的疾病预防控制和罪犯的医疗卫生工作列入监狱所在地区规划。")
      "第79条第2款规定列入监狱所在地区规划。"])

theorem art79_basic_medical_iff (f : Art79BasicMedicalFacts) :
    ((art79BasicMedicalModel.expected f).basicMedicalCatalogAligned = .established ↔
      f.drugServiceConsumablesMatchLocalInsurance = .established) ∧
    ((art79BasicMedicalModel.expected f).basicMedicalCatalogAligned = .negated ↔
      f.drugServiceConsumablesMatchLocalInsurance = .negated) ∧
    ((art79BasicMedicalModel.expected f).includedInLocalPlanning = .established ↔
      f.diseaseControlAndHealthInLocalPlan = .established) ∧
    ((art79BasicMedicalModel.expected f).includedInLocalPlanning = .negated ↔
      f.diseaseControlAndHealthInLocalPlan = .negated) := by
  rcases f with ⟨a, b⟩
  simp [art79BasicMedicalModel, LawSource.SourceText.literalModel, LegalModel.literal]

/-- 第80条核查输入。 -/
@[legal_model] structure Art80SocialInsuranceFacts where
  hasPreOrPostPrisonSocialInsuranceContinuityNeed : FactStatus
  handledPerStateRulesWithPrisonAssistance : FactStatus
  jointlyFormulatedByJusticeHrssAndMedSec : FactStatus
  deriving DecidableEq, Repr

/-- 第80条双输出：`(社保接续协助办理合规, 具体办法联合制定主体合规)`。 -/
@[legal_model] structure Art80SocialInsuranceResult where
  continuityAssistanceCompliant : FactStatus
  rulemakingAuthorityCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第80条：入狱前、刑满释放后社保接续按国家规定办理并由监狱及有关部门协助；具体办法由国务院司法行政部门会同人社、医保等部门制定。 -/
@[legal_model] def art80SocialInsuranceModel :
    LegalModel (Art80SocialInsuranceFacts → Art80SocialInsuranceResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 80) "1"
    "罪犯在监狱服刑期间，有关其入狱前、刑满释放后参加社会保险的接续问题，按照国家有关规定办理，监狱和有关部门应当给予协助。具体办法由国务院司法行政部门会同人力资源社会保障、医疗保障等部门制定。").literalModel
    "服刑期间涉入狱前及释放后社保接续时须按国家规定办理并由监狱及有关部门协助；具体办法须由国务院司法行政部门会同人力资源社会保障、医疗保障等部门联合制定。"
    "两项结果独立记账。"
    (fun f =>
      { continuityAssistanceCompliant := f.hasPreOrPostPrisonSocialInsuranceContinuityNeed.not.or
          f.handledPerStateRulesWithPrisonAssistance
        rulemakingAuthorityCompliant := f.jointlyFormulatedByJusticeHrssAndMedSec })

theorem art80_social_insurance_iff (f : Art80SocialInsuranceFacts) :
    ((art80SocialInsuranceModel.expected f).continuityAssistanceCompliant = .established ↔
      f.hasPreOrPostPrisonSocialInsuranceContinuityNeed = .negated ∨
      f.handledPerStateRulesWithPrisonAssistance = .established) ∧
    ((art80SocialInsuranceModel.expected f).continuityAssistanceCompliant = .negated ↔
      f.hasPreOrPostPrisonSocialInsuranceContinuityNeed = .established ∧
      f.handledPerStateRulesWithPrisonAssistance = .negated) ∧
    ((art80SocialInsuranceModel.expected f).rulemakingAuthorityCompliant = .established ↔
      f.jointlyFormulatedByJusticeHrssAndMedSec = .established) ∧
    ((art80SocialInsuranceModel.expected f).rulemakingAuthorityCompliant = .negated ↔
      f.jointlyFormulatedByJusticeHrssAndMedSec = .negated) := by
  rcases f with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> decide

/-! ## 第81条：罪犯服刑期间死亡之双通知、检察监督与非正常死亡强制鉴定 -/

/-- 第81条核查输入。 -/
@[legal_model] structure Art81PrisonerDeathFacts where
  diedDuringImprisonment : FactStatus
  isAbnormalDeath : FactStatus
  procuratorateDoubtsInvestigationResult : FactStatus
  causeOfDeathDetermined : FactStatus
  deriving DecidableEq, Repr

/-- 第81条四输出：`(立即通知近亲属/监护人及检察院, 检察院可委托司法鉴定, 非正常死亡强制检验并委托鉴定, 死因确定后处理尸体遗物)`。 -/
@[legal_model] structure Art81PrisonerDeathResult where
  immediateDualNoticeRequired : FactStatus
  procuratorateDiscretionaryAppraisalPermitted : FactStatus
  abnormalDeathMandatoryAppraisalRequired : FactStatus
  remainsAndEffectsHandlingPermitted : FactStatus
  deriving DecidableEq, Repr

/-- 第81条：区分一般死亡（检察院有疑义可委托鉴定）与非正常死亡（检察院必须立即检验并委托司法鉴定），并锁定死因确定为处理尸体遗物前置要件。 -/
@[legal_model] def art81PrisonerDeathModel :
    LegalModel (Art81PrisonerDeathFacts → Art81PrisonerDeathResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 81) "1"
    "罪犯在监狱服刑期间死亡的，监狱应当立即通知罪犯的近亲属或者监护人，并立即通知人民检察院。").literalModel
    "服刑期间死亡即触发立即通知近亲属/监护人及检察院；一般死亡由检察院到场监督，有疑义可委托鉴定；非正常死亡强制由检察院立即检验并委托司法鉴定；死因确定后方可按规定处理尸体遗物。"
    "一般死亡与非正常死亡的鉴定义务（可委托 vs 应当委托）清晰分离。"
    (fun f =>
      { immediateDualNoticeRequired := f.diedDuringImprisonment
        procuratorateDiscretionaryAppraisalPermitted :=
          f.diedDuringImprisonment.and f.procuratorateDoubtsInvestigationResult
        abnormalDeathMandatoryAppraisalRequired :=
          f.diedDuringImprisonment.and f.isAbnormalDeath
        remainsAndEffectsHandlingPermitted :=
          f.diedDuringImprisonment.and f.causeOfDeathDetermined })
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 81) "2"
         "人民检察院接到通知后，应当立即到场，监督监狱对死亡原因进行调查。人民检察院对监狱的调查结果没有疑义的，应当通知监狱；对调查结果有疑义的，可以委托司法鉴定机构对死亡原因作出鉴定。罪犯近亲属或者监护人对监狱的调查结果有疑义的，可以向人民检察院提出，由人民检察院依法作出处理。")
         "第81条第2款规定检察院到场监督及有疑义委托鉴定。",
       .related (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 81) "3"
         "罪犯非正常死亡的，人民检察院应当立即检验，委托司法鉴定机构对死亡原因作出鉴定。")
         "第81条第3款规定非正常死亡强制立即检验与司法鉴定。",
       .related (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 81) "4"
         "罪犯死亡原因确定后，监狱应当按照有关规定处理罪犯尸体、遗物。")
         "第81条第4款规定死因确定后处理尸体、遗物。"])

theorem art81_prisoner_death_iff (f : Art81PrisonerDeathFacts) :
    ((art81PrisonerDeathModel.expected f).immediateDualNoticeRequired = .established ↔
      f.diedDuringImprisonment = .established) ∧
    ((art81PrisonerDeathModel.expected f).immediateDualNoticeRequired = .negated ↔
      f.diedDuringImprisonment = .negated) ∧
    ((art81PrisonerDeathModel.expected f).procuratorateDiscretionaryAppraisalPermitted = .established ↔
      f.diedDuringImprisonment = .established ∧ f.procuratorateDoubtsInvestigationResult = .established) ∧
    ((art81PrisonerDeathModel.expected f).procuratorateDiscretionaryAppraisalPermitted = .negated ↔
      f.diedDuringImprisonment = .negated ∨ f.procuratorateDoubtsInvestigationResult = .negated) ∧
    ((art81PrisonerDeathModel.expected f).abnormalDeathMandatoryAppraisalRequired = .established ↔
      f.diedDuringImprisonment = .established ∧ f.isAbnormalDeath = .established) ∧
    ((art81PrisonerDeathModel.expected f).abnormalDeathMandatoryAppraisalRequired = .negated ↔
      f.diedDuringImprisonment = .negated ∨ f.isAbnormalDeath = .negated) ∧
    ((art81PrisonerDeathModel.expected f).remainsAndEffectsHandlingPermitted = .established ↔
      f.diedDuringImprisonment = .established ∧ f.causeOfDeathDetermined = .established) ∧
    ((art81PrisonerDeathModel.expected f).remainsAndEffectsHandlingPermitted = .negated ↔
      f.diedDuringImprisonment = .negated ∨ f.causeOfDeathDetermined = .negated) := by
  rcases f with ⟨d, ab, dbt, det⟩
  simp [art81PrisonerDeathModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, and_negated_iff]

/-! ## 第82条：日常考核制度、异议及时处理与检察监督 -/

/-- 第82条核查输入。 -/
@[legal_model] structure Art82AssessmentFacts where
  assessmentSystemEstablished : FactStatus
  prisonerObjectedToResult : FactStatus
  objectionHandledTimely : FactStatus
  acceptsProcuratorialSupervision : FactStatus
  deriving DecidableEq, Repr

/-- 第82条双输出：`(日常考核与检察监督合规, 考核异议及时处理合规)`。 -/
@[legal_model] structure Art82AssessmentResult where
  assessmentAndSupervisionCompliant : FactStatus
  objectionHandlingCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第82条：建立日常考核并接受检察监督，罪犯提出异议的监狱应当及时处理。 -/
@[legal_model] def art82AssessmentModel : LegalModel (Art82AssessmentFacts → Art82AssessmentResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 82) "1" "监狱应当按照有关规定建立罪犯的日常考核制度，考核结果作为对罪犯奖励和处罚的依据。").literalModel
    "监狱建立日常考核制度并依法接受检察院监督；罪犯对考核结果有异议时监狱应当及时处理。"
    "无异议时异议处理分支自动合规。"
    (fun f =>
      { assessmentAndSupervisionCompliant := f.assessmentSystemEstablished.and f.acceptsProcuratorialSupervision
        objectionHandlingCompliant := f.prisonerObjectedToResult.not.or f.objectionHandledTimely })
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 82) "2" "罪犯对考核结果有异议的，可以向监狱提出，监狱应当及时处理。")
         "第82条第2款规定考核异议及时处理义务。",
       .related (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 82) "3" "监狱对罪犯的考核工作应当依法接受人民检察院的监督。")
         "第82条第3款规定考核接受检察监督。"])

theorem art82_assessment_iff (f : Art82AssessmentFacts) :
    ((art82AssessmentModel.expected f).assessmentAndSupervisionCompliant = .established ↔
      f.assessmentSystemEstablished = .established ∧ f.acceptsProcuratorialSupervision = .established) ∧
    ((art82AssessmentModel.expected f).assessmentAndSupervisionCompliant = .negated ↔
      f.assessmentSystemEstablished = .negated ∨ f.acceptsProcuratorialSupervision = .negated) ∧
    ((art82AssessmentModel.expected f).objectionHandlingCompliant = .established ↔
      f.prisonerObjectedToResult = .negated ∨ f.objectionHandledTimely = .established) ∧
    ((art82AssessmentModel.expected f).objectionHandlingCompliant = .negated ↔
      f.prisonerObjectedToResult = .established ∧ f.objectionHandledTimely = .negated) := by
  rcases f with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-! ## 第83条：罪犯八项奖励情形与三类奖励措施 -/

/-- 第83条明列的八项可以给予奖励的情形。 -/
@[legal_model, legal_non_action] inductive PrisonRewardGround where
  | goodDisciplineStudyLaborRemorse
  | reportOrPreventCrimeVerified
  | assistCaptureInvestigatedOrSuspect
  | exceedLaborQuota
  | saveMaterialsOrCareForPublicProperty
  | techInnovationOrTeachSkills
  | contributeToDisasterPrevention
  | otherContributionToStateAndSociety
  deriving DecidableEq, Repr

/-- 第83条明列的三类行政奖励措施。 -/
@[legal_model, legal_non_action] inductive PrisonRewardMeasure where
  | praise
  | materialReward
  | meritCitation
  deriving DecidableEq, Repr

@[legal_model] def art83RewardGrounds : LegalModel (List PrisonRewardGround) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 83) "1"
    "罪犯有下列情形之一的，监狱可以给予表扬、物质奖励或者记功：（一）遵守监规纪律，努力学习，积极劳动，有认罪服法表现的；（二）检举、揭发、阻止监狱内外违法犯罪活动，或者提供破案线索，经查证属实的；（三）协助监察机关、司法机关抓捕被调查人、犯罪嫌疑人的；（四）超额完成劳动任务的；（五）节约原材料或者爱护公物，有成绩的；（六）进行技术革新或者传授劳动技术，有一定成效的；（七）在防止或者消除灾害事故中做出一定贡献的；（八）对国家和社会有其他贡献的。").literalModel
    "罪犯具备八项情形之一即可由监狱给予表扬、物质奖励或记功；其中第（二）项检举揭发阻止或提供线索须经查证属实。"
    "具体评定细则衔接第82条日常考核制度。"
    [.goodDisciplineStudyLaborRemorse, .reportOrPreventCrimeVerified,
     .assistCaptureInvestigatedOrSuspect, .exceedLaborQuota,
     .saveMaterialsOrCareForPublicProperty, .techInnovationOrTeachSkills,
     .contributeToDisasterPrevention, .otherContributionToStateAndSociety]

@[legal_model] def art83RewardGroundsMap : EnumerationMapping art83RewardGrounds :=
  art83RewardGrounds.mapAtoms
    [("遵守监规纪律，努力学习，积极劳动，有认罪服法表现的", .goodDisciplineStudyLaborRemorse),
     ("检举、揭发、阻止监狱内外违法犯罪活动，或者提供破案线索，经查证属实的", .reportOrPreventCrimeVerified),
     ("协助监察机关、司法机关抓捕被调查人、犯罪嫌疑人的", .assistCaptureInvestigatedOrSuspect),
     ("超额完成劳动任务的", .exceedLaborQuota),
     ("节约原材料或者爱护公物，有成绩的", .saveMaterialsOrCareForPublicProperty),
     ("进行技术革新或者传授劳动技术，有一定成效的", .techInnovationOrTeachSkills),
     ("在防止或者消除灾害事故中做出一定贡献的", .contributeToDisasterPrevention),
     ("对国家和社会有其他贡献的", .otherContributionToStateAndSociety)]

@[legal_model] def art83RewardMeasures : LegalModel (List PrisonRewardMeasure) :=
  art83RewardGrounds.withExpected [.praise, .materialReward, .meritCitation]

@[legal_model] def art83RewardMeasuresMap : EnumerationMapping art83RewardMeasures :=
  art83RewardMeasures.mapAtoms
    [("表扬", .praise), ("物质奖励", .materialReward), ("记功", .meritCitation)]

/-- 第83条奖励核查输入。 -/
@[legal_model] structure Art83RewardFacts where
  ground : Option PrisonRewardGround
  measure : PrisonRewardMeasure
  groundFactOccurred : FactStatus
  verifiedTrue : FactStatus
  deriving DecidableEq, Repr

/-- 第83条：具备任一法定奖励情形可给予三类奖励之一；第（二）项另须核定“经查证属实”。 -/
@[legal_model] def art83RewardModel : LegalModel (Art83RewardFacts → FactStatus) :=
  art83RewardGrounds.withExpected
    (fun f =>
      match f.ground with
      | none => f.groundFactOccurred.and .undetermined
      | some .reportOrPreventCrimeVerified => f.groundFactOccurred.and f.verifiedTrue
      | some _ => f.groundFactOccurred)

theorem art83_reward_iff (f : Art83RewardFacts) :
    (art83RewardModel.expected f = .established ↔
      f.groundFactOccurred = .established ∧
      ((f.ground = some .reportOrPreventCrimeVerified ∧ f.verifiedTrue = .established) ∨
       (f.ground.isSome = true ∧ f.ground ≠ some .reportOrPreventCrimeVerified))) ∧
    (art83RewardModel.expected f = .negated ↔
      f.groundFactOccurred = .negated ∨
      (f.ground = some .reportOrPreventCrimeVerified ∧ f.verifiedTrue = .negated)) := by
  rcases f with ⟨g, m, occ, ver⟩
  cases m <;> cases g with
  | none =>
    simp [art83RewardModel, LegalModel.withExpected, FactStatus.and_eq_established_iff, and_negated_iff]
  | some gr =>
    cases gr <;>
      simp [art83RewardModel, LegalModel.withExpected, FactStatus.and_eq_established_iff, and_negated_iff]

/-! ## 第84条：十二项破坏监管秩序惩处、禁闭十五日以下上限与刑责衔接 -/

/-- 第84条第1款明列的十二项破坏监管秩序行为。 -/
@[legal_model, legal_non_action] inductive PrisonPenaltyGround where
  | gatherAndCauseDisturbance
  | threatenInsultOrAssaultStaff
  | bullyOtherPrisoners
  | theftGamblingFightingOrProvocation
  | ableBodiedRefuseLaborUnreformed
  | intentionallyViolateLaborRulesOrDamageTools
  | resistReformBySelfHarmOrHungerStrike
  | intentionallyDestroyPrisonFacilities
  | passUseHideOrMakeContraband
  | crossCordonOrLeaveDesignatedArea
  | organizeOthersToDisruptOrder
  | otherOrderDisruptingActs
  deriving DecidableEq, Repr

/-- 第84条第1款明列的三类纪律处分措施。 -/
@[legal_model, legal_non_action] inductive PrisonPenaltyMeasure where
  | warning
  | demerit
  | solitaryConfinement
  deriving DecidableEq, Repr

@[legal_model] def art84PenaltyGrounds : LegalModel (List PrisonPenaltyGround) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 84) "1"
    "罪犯有下列破坏监管秩序情形之一的，监狱可以给予警告、记过或者禁闭：（一）聚众哄闹监狱，扰乱正常监管秩序的；（二）威胁、侮辱、袭击、殴打监狱人民警察或者其他人员的；（三）欺压其他罪犯的；（四）偷窃、赌博、打架斗殴、寻衅滋事的；（五）有劳动能力拒不参加劳动或者消极怠工，经教育不改的；（六）在劳动中故意违反操作规程，或者有意损坏劳动工具等劳动资料的；（七）以自伤、自残、自杀、绝食等手段抗拒改造的；（八）故意破坏监狱设备、设施的；（九）传递、使用、私藏、制作违禁物品的；（十）擅自超越警戒线或者离开规定区域的；（十一）组织其他罪犯破坏监管秩序的；（十二）有破坏监管秩序的其他行为的。").literalModel
    "罪犯有十二项破坏监管秩序行为之一的可给予警告、记过或禁闭；其中第（五）项须同时核定“有劳动能力”与“经教育不改”；禁闭期限为15日以下（依第120条含15日，须为正日数）；构成犯罪的依法追究刑事责任。"
    "禁闭期限0日或16日以上恒否定，未核定时保持 `.undetermined`。"
    [.gatherAndCauseDisturbance, .threatenInsultOrAssaultStaff, .bullyOtherPrisoners,
     .theftGamblingFightingOrProvocation, .ableBodiedRefuseLaborUnreformed,
     .intentionallyViolateLaborRulesOrDamageTools, .resistReformBySelfHarmOrHungerStrike,
     .intentionallyDestroyPrisonFacilities, .passUseHideOrMakeContraband,
     .crossCordonOrLeaveDesignatedArea, .organizeOthersToDisruptOrder,
     .otherOrderDisruptingActs]
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 84) "2" "对罪犯实行禁闭的期限为十五日以下。")
         "第84条第2款规定禁闭期限上限为15日以下（依第120条含本数）。",
       .related (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 84) "3" "罪犯有本条列举的行为，构成犯罪的，依法追究刑事责任。")
         "第84条第3款规定构成犯罪追究刑事责任。"])

@[legal_model] def art84PenaltyGroundsMap : EnumerationMapping art84PenaltyGrounds :=
  art84PenaltyGrounds.mapAtoms
    [("聚众哄闹监狱，扰乱正常监管秩序的", .gatherAndCauseDisturbance),
     ("威胁、侮辱、袭击、殴打监狱人民警察或者其他人员的", .threatenInsultOrAssaultStaff),
     ("欺压其他罪犯的", .bullyOtherPrisoners),
     ("偷窃、赌博、打架斗殴、寻衅滋事的", .theftGamblingFightingOrProvocation),
     ("有劳动能力拒不参加劳动或者消极怠工，经教育不改的", .ableBodiedRefuseLaborUnreformed),
     ("在劳动中故意违反操作规程，或者有意损坏劳动工具等劳动资料的", .intentionallyViolateLaborRulesOrDamageTools),
     ("以自伤、自残、自杀、绝食等手段抗拒改造的", .resistReformBySelfHarmOrHungerStrike),
     ("故意破坏监狱设备、设施的", .intentionallyDestroyPrisonFacilities),
     ("传递、使用、私藏、制作违禁物品的", .passUseHideOrMakeContraband),
     ("擅自超越警戒线或者离开规定区域的", .crossCordonOrLeaveDesignatedArea),
     ("组织其他罪犯破坏监管秩序的", .organizeOthersToDisruptOrder),
     ("有破坏监管秩序的其他行为的", .otherOrderDisruptingActs)]

@[legal_model] def art84PenaltyMeasures : LegalModel (List PrisonPenaltyMeasure) :=
  art84PenaltyGrounds.withExpected [.warning, .demerit, .solitaryConfinement]

@[legal_model] def art84PenaltyMeasuresMap : EnumerationMapping art84PenaltyMeasures :=
  art84PenaltyMeasures.mapAtoms
    [("警告", .warning), ("记过", .demerit), ("禁闭", .solitaryConfinement)]

/-- 第84条惩处核查输入。 -/
@[legal_model] structure Art84PenaltyFacts where
  ground : Option PrisonPenaltyGround
  measure : PrisonPenaltyMeasure
  actOccurred : FactStatus
  hasLaborCapacity : FactStatus
  unreformedAfterEducation : FactStatus
  solitaryDays : Option Nat
  constitutesCrime : FactStatus
  deriving DecidableEq, Repr

/-- 第84条三输出：`(纪律处分具备法定事由, 禁闭期限1至15日合法, 构成犯罪依法追究刑责)`。 -/
@[legal_model] structure Art84PenaltyResult where
  penaltyPermitted : FactStatus
  solitaryDurationLawful : FactStatus
  criminalLiabilityTriggered : FactStatus
  deriving DecidableEq, Repr

/-- 第84条：核验十二项破坏监管秩序行为（含第5项劳动能力与经教育不改）、禁闭1–15日上限及刑责衔接。 -/
@[legal_model] def art84PenaltyModel : LegalModel (Art84PenaltyFacts → Art84PenaltyResult) :=
  art84PenaltyGrounds.withExpected
    (fun f =>
      let groundOk : FactStatus :=
        match f.ground with
        | none => f.actOccurred.and .undetermined
        | some .ableBodiedRefuseLaborUnreformed =>
          FactStatus.all [f.actOccurred, f.hasLaborCapacity, f.unreformedAfterEducation]
        | some _ => f.actOccurred
      let durOk : FactStatus :=
        match f.measure with
        | .warning | .demerit => .established
        | .solitaryConfinement =>
          match f.solitaryDays with
          | none => .undetermined
          | some d => .ofBool (decide (1 ≤ d ∧ d ≤ 15))
      { penaltyPermitted := groundOk.and durOk
        solitaryDurationLawful := durOk
        criminalLiabilityTriggered := groundOk.and f.constitutesCrime })

theorem art84_penalty_iff (f : Art84PenaltyFacts) :
    ((art84PenaltyModel.expected f).solitaryDurationLawful = .established ↔
      f.measure ≠ .solitaryConfinement ∨
      ∃ d, f.solitaryDays = some d ∧ 1 ≤ d ∧ d ≤ 15) ∧
    ((art84PenaltyModel.expected f).solitaryDurationLawful = .negated ↔
      f.measure = .solitaryConfinement ∧
      ∃ d, f.solitaryDays = some d ∧ (d = 0 ∨ 15 < d)) ∧
    ((art84PenaltyModel.expected f).penaltyPermitted = .established ↔
      f.actOccurred = .established ∧
      ((f.ground = some .ableBodiedRefuseLaborUnreformed ∧
        f.hasLaborCapacity = .established ∧ f.unreformedAfterEducation = .established) ∨
       (f.ground.isSome = true ∧ f.ground ≠ some .ableBodiedRefuseLaborUnreformed)) ∧
      (f.measure ≠ .solitaryConfinement ∨ ∃ d, f.solitaryDays = some d ∧ 1 ≤ d ∧ d ≤ 15)) ∧
    ((art84PenaltyModel.expected f).penaltyPermitted = .negated ↔
      f.actOccurred = .negated ∨
      (f.ground = some .ableBodiedRefuseLaborUnreformed ∧
       (f.hasLaborCapacity = .negated ∨ f.unreformedAfterEducation = .negated)) ∨
      (f.measure = .solitaryConfinement ∧ ∃ d, f.solitaryDays = some d ∧ (d = 0 ∨ 15 < d))) ∧
    ((art84PenaltyModel.expected f).criminalLiabilityTriggered = .established ↔
      f.actOccurred = .established ∧
      ((f.ground = some .ableBodiedRefuseLaborUnreformed ∧
        f.hasLaborCapacity = .established ∧ f.unreformedAfterEducation = .established) ∨
       (f.ground.isSome = true ∧ f.ground ≠ some .ableBodiedRefuseLaborUnreformed)) ∧
      f.constitutesCrime = .established) ∧
    ((art84PenaltyModel.expected f).criminalLiabilityTriggered = .negated ↔
      f.actOccurred = .negated ∨
      (f.ground = some .ableBodiedRefuseLaborUnreformed ∧
       (f.hasLaborCapacity = .negated ∨ f.unreformedAfterEducation = .negated)) ∨
      f.constitutesCrime = .negated) := by
  rcases f with ⟨g, m, act, cap, unref, sd, cr⟩
  have hsd : ∀ d : Nat, (1 ≤ d → 15 < d) ↔ (d = 0 ∨ 15 < d) := fun d => by omega
  cases m <;> cases sd <;> cases g with
  | none =>
    simp [art84PenaltyModel, LegalModel.withExpected,
      FactStatus.and_eq_established_iff, and_negated_iff,
      ofBool_established_iff, ofBool_negated_iff, hsd]
  | some gr =>
    cases gr <;>
      simp [art84PenaltyModel, LegalModel.withExpected, FactStatus.all,
        FactStatus.and_eq_established_iff, and_negated_iff,
        ofBool_established_iff, ofBool_negated_iff, hsd, and_assoc, or_assoc]

/-! ## 第87–91条：解回办案批准、服刑期间故意犯罪从重、狱内侦查、脱逃追捕与外部协助 -/

/-- 第87条明列可以因办案需要申请解回罪犯的五类机关。 -/
@[legal_model, legal_non_action] inductive CaseTransferRequestingOrgan where
  | supervisoryOrgan
  | peoplesCourt
  | peoplesProcuratorate
  | publicSecurityOrgan
  | stateSecurityOrgan
  deriving DecidableEq, Repr

@[legal_model] def art87RequestingOrgans : LegalModel (List CaseTransferRequestingOrgan) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 87) "1"
    "监察机关、人民法院、人民检察院、公安机关、国家安全机关因办案需要将罪犯解回调查、侦查、起诉、审判的，应当经省、自治区、直辖市监狱管理机关批准。").literalModel
    "五类办案机关因调查、侦查、起诉、审判需要解回罪犯的，一律须经省级监狱管理机关批准。"
    "监狱单方批准无效。"
    [.supervisoryOrgan, .peoplesCourt, .peoplesProcuratorate, .publicSecurityOrgan, .stateSecurityOrgan]

@[legal_model] def art87RequestingOrgansMap : EnumerationMapping art87RequestingOrgans :=
  art87RequestingOrgans.mapAtoms
    [("监察机关", .supervisoryOrgan), ("人民法院", .peoplesCourt),
     ("人民检察院", .peoplesProcuratorate), ("公安机关", .publicSecurityOrgan),
     ("国家安全机关", .stateSecurityOrgan)]

@[legal_model, legal_organization_use] def art87RequestingOrgansOrgRefs :
    OrganizationReferences art87RequestingOrgansMap :=
  art87RequestingOrgansMap.orgRefs fun
    | .supervisoryOrgan => some (.organizationType CnLaw.Semantics.OrganizationAuthority.supervisionType)
    | .peoplesCourt => some (.organizationType CnLaw.Semantics.OrganizationAuthority.peopleCourtType)
    | .peoplesProcuratorate => some (.organizationType CnLaw.Semantics.OrganizationAuthority.peopleProcuratorateType)
    | .publicSecurityOrgan => some (.organizationType CnLaw.Semantics.OrganizationAuthority.publicSecurityType)
    | _ => none

/-- 第87条核查输入。 -/
@[legal_model] structure Art87CaseTransferFacts where
  requestingOrgan : Option CaseTransferRequestingOrgan
  neededForCaseHandling : FactStatus
  approvedByProvincialPrisonAdmin : FactStatus
  deriving DecidableEq, Repr

/-- 第87条：五类办案机关因办案需要解回罪犯须经省级监狱管理机关批准。 -/
@[legal_model] def art87CaseTransferModel : LegalModel (Art87CaseTransferFacts → FactStatus) :=
  art87RequestingOrgans.withExpected
    (fun f =>
      let orgOk : FactStatus := match f.requestingOrgan with | none => .undetermined | some _ => .established
      FactStatus.all [orgOk, f.neededForCaseHandling, f.approvedByProvincialPrisonAdmin])

theorem art87_case_transfer_iff (f : Art87CaseTransferFacts) :
    (art87CaseTransferModel.expected f = .established ↔
      f.requestingOrgan.isSome = true ∧
      f.neededForCaseHandling = .established ∧
      f.approvedByProvincialPrisonAdmin = .established) ∧
    (art87CaseTransferModel.expected f = .negated ↔
      f.neededForCaseHandling = .negated ∨
      f.approvedByProvincialPrisonAdmin = .negated) := by
  rcases f with ⟨org, need, app⟩
  cases org with
  | none =>
    simp [art87CaseTransferModel, LegalModel.withExpected, FactStatus.all,
      FactStatus.and_eq_established_iff, and_negated_iff]
  | some o =>
    cases o <;>
      simp [art87CaseTransferModel, LegalModel.withExpected, FactStatus.all,
        FactStatus.and_eq_established_iff, and_negated_iff]

/-- 第88条核查输入。 -/
@[legal_model] structure Art88IntentionalCrimeFacts where
  committedDuringImprisonment : FactStatus
  isIntentionalCrime : FactStatus
  deriving DecidableEq, Repr

/-- 第88条：罪犯在服刑期间故意犯罪的，依法从重处罚（过失犯罪恒否定适用本条从重）。 -/
@[legal_model] def art88IntentionalCrimeModel : LegalModel (Art88IntentionalCrimeFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 88) "1" "罪犯在服刑期间故意犯罪的，依法从重处罚。").literalModel
    "服刑期间实施故意犯罪触发依法从重处罚；非故意（过失）犯罪不触发本条从重条款。"
    "具体数罪并罚计算依刑法第71条另核。"
    (fun f => f.committedDuringImprisonment.and f.isIntentionalCrime)

theorem art88_intentional_crime_iff (f : Art88IntentionalCrimeFacts) :
    (art88IntentionalCrimeModel.expected f = .established ↔
      f.committedDuringImprisonment = .established ∧ f.isIntentionalCrime = .established) ∧
    (art88IntentionalCrimeModel.expected f = .negated ↔
      f.committedDuringImprisonment = .negated ∨ f.isIntentionalCrime = .negated) := by
  rcases f with ⟨a, b⟩
  simp [art88IntentionalCrimeModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, and_negated_iff]

/-- 第89条核查输入。 -/
@[legal_model] structure Art89PrisonInvestigationFacts where
  suspectedCrimeInsidePrison : FactStatus
  investigationConcluded : FactStatus
  factsClearAndEvidenceSufficient : FactStatus
  deriving DecidableEq, Repr

/-- 第89条双输出：`(由监狱立案侦查, 应当出具起诉意见书连同案卷证据移送人民检察院)`。 -/
@[legal_model] structure Art89PrisonInvestigationResult where
  prisonInvestigationJurisdiction : FactStatus
  transferToProcuratorateRequired : FactStatus
  deriving DecidableEq, Repr

/-- 第89条：狱内涉嫌犯罪案件由监狱立案侦查；侦查终结且犯罪事实清楚、证据确实充分的，移送人民检察院。 -/
@[legal_model] def art89PrisonInvestigationModel :
    LegalModel (Art89PrisonInvestigationFacts → Art89PrisonInvestigationResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 89) "1"
    "罪犯在监狱内涉嫌犯罪的案件，由监狱立案侦查。侦查终结后，犯罪事实清楚，证据确实、充分的，出具起诉意见书，连同案卷、证据材料一并移送人民检察院。").literalModel
    "罪犯在监狱内涉嫌犯罪由监狱立案侦查；侦查终结后同时满足犯罪事实清楚及证据确实充分的，出具起诉意见书连同案卷证据移送检察院。"
    "狱外犯罪管辖依刑诉法另核。"
    (fun f =>
      { prisonInvestigationJurisdiction := f.suspectedCrimeInsidePrison
        transferToProcuratorateRequired := FactStatus.all
          [f.suspectedCrimeInsidePrison, f.investigationConcluded, f.factsClearAndEvidenceSufficient] })

theorem art89_prison_investigation_iff (f : Art89PrisonInvestigationFacts) :
    ((art89PrisonInvestigationModel.expected f).prisonInvestigationJurisdiction = .established ↔
      f.suspectedCrimeInsidePrison = .established) ∧
    ((art89PrisonInvestigationModel.expected f).prisonInvestigationJurisdiction = .negated ↔
      f.suspectedCrimeInsidePrison = .negated) ∧
    ((art89PrisonInvestigationModel.expected f).transferToProcuratorateRequired = .established ↔
      f.suspectedCrimeInsidePrison = .established ∧
      f.investigationConcluded = .established ∧
      f.factsClearAndEvidenceSufficient = .established) ∧
    ((art89PrisonInvestigationModel.expected f).transferToProcuratorateRequired = .negated ↔
      f.suspectedCrimeInsidePrison = .negated ∨
      f.investigationConcluded = .negated ∨
      f.factsClearAndEvidenceSufficient = .negated) := by
  rcases f with ⟨a, b, c⟩
  simp [art89PrisonInvestigationModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, and_negated_iff]

/-- 第90条核查输入。 -/
@[legal_model] structure Art90EscapePursuitFacts where
  escapeDiscovered : FactStatus
  canCaptureImmediately : FactStatus
  deriving DecidableEq, Repr

/-- 第90条双输出：`(监狱应当即时抓获, 应当立即通知公安机关负责追捕并密切配合)`。 -/
@[legal_model] structure Art90EscapePursuitResult where
  immediateCaptureRequired : FactStatus
  policePursuitAndCoopRequired : FactStatus
  deriving DecidableEq, Repr

/-- 第90条：发现在押罪犯脱逃应当即时抓获；不能即时抓获的应当立即通知公安机关负责追捕、监狱密切配合。 -/
@[legal_model] def art90EscapePursuitModel :
    LegalModel (Art90EscapePursuitFacts → Art90EscapePursuitResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 90) "1"
    "监狱发现在押罪犯脱逃，应当即时将其抓获；不能即时抓获的，应当立即通知公安机关，由公安机关负责追捕，监狱密切配合。").literalModel
    "发现脱逃即触发监狱即时抓获义务；不能即时抓获时触发立即通知公安机关追捕与监狱密切配合义务。"
    "能否即时抓获未核定时，通知公安分支保持 `.undetermined`。"
    (fun f =>
      { immediateCaptureRequired := f.escapeDiscovered
        policePursuitAndCoopRequired := f.escapeDiscovered.and f.canCaptureImmediately.not })

theorem art90_escape_pursuit_iff (f : Art90EscapePursuitFacts) :
    ((art90EscapePursuitModel.expected f).immediateCaptureRequired = .established ↔
      f.escapeDiscovered = .established) ∧
    ((art90EscapePursuitModel.expected f).immediateCaptureRequired = .negated ↔
      f.escapeDiscovered = .negated) ∧
    ((art90EscapePursuitModel.expected f).policePursuitAndCoopRequired = .established ↔
      f.escapeDiscovered = .established ∧ f.canCaptureImmediately = .negated) ∧
    ((art90EscapePursuitModel.expected f).policePursuitAndCoopRequired = .negated ↔
      f.escapeDiscovered = .negated ∨ f.canCaptureImmediately = .established) := by
  rcases f with ⟨a, b⟩
  cases a <;> cases b <;> decide

/-- 第91条核查输入。 -/
@[legal_model] structure Art91ExternalAssistFacts where
  handlingPrisonCrimeCase : FactStatus
  needsCriminalTechSupport : FactStatus
  needsOutsideInvestigativeOrCompulsoryMeasures : FactStatus
  deriving DecidableEq, Repr

/-- 第91条：办理狱内涉嫌犯罪案件需刑事技术支持或狱外侦查/强制措施的，公安机关等有关单位应当依法协助。 -/
@[legal_model] def art91ExternalAssistModel : LegalModel (Art91ExternalAssistFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 91) "1"
    "监狱办理罪犯监狱内涉嫌犯罪案件，需要相关刑事技术支持、在监狱外采取侦查措施和刑事强制措施的，公安机关等有关单位应当依法提供协助。").literalModel
    "办理狱内犯罪案件需刑事技术支持或需在狱外采取侦查/刑事强制措施任一情形时，公安机关等有关单位负有依法协助义务。"
    "两类协助触发情形任一成立即可触发协助义务。"
    (fun f => f.handlingPrisonCrimeCase.and
      (f.needsCriminalTechSupport.or f.needsOutsideInvestigativeOrCompulsoryMeasures))

theorem art91_external_assist_iff (f : Art91ExternalAssistFacts) :
    (art91ExternalAssistModel.expected f = .established ↔
      f.handlingPrisonCrimeCase = .established ∧
      (f.needsCriminalTechSupport = .established ∨ f.needsOutsideInvestigativeOrCompulsoryMeasures = .established)) ∧
    (art91ExternalAssistModel.expected f = .negated ↔
      f.handlingPrisonCrimeCase = .negated ∨
      (f.needsCriminalTechSupport = .negated ∧ f.needsOutsideInvestigativeOrCompulsoryMeasures = .negated)) := by
  rcases f with ⟨a, b, c⟩
  simp [art91ExternalAssistModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, and_negated_iff,
    or_established_iff, FactStatus.or_eq_negated_iff]

end CnLaw.Semantics.Administrative.PrisonLaw.PrisonAdministration
