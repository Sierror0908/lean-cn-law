import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.Interpretation

/-!
# 《中华人民共和国香港特别行政区维护国家安全法》罪行和处罚（第三章第一至五节 第 20–35 条）

- 正式法名：《中华人民共和国香港特别行政区维护国家安全法》（全国目录 `cn_02_047`）
- 版本与生效：2020 年 6 月 30 日第十三届全国人民代表大会常务委员会第二十次会议通过，同日公布施行
  （官方全文见中国人大网 `http://www.npc.gov.cn/npc/c2/c30834/202007/t20200701_306793.html`，固定镜像 `lexifina/china-law@8cfb75cf/法律/香港特别行政区维护国家安全法`）
- 已建模条款：第三章第一至五节全部 16 条（第 20–35 条）；第三章第六节效力范围（第 36–39 条）已由既有 `JurisdictionAndProcedure.lean` 覆盖，零重叠。
- 阅读导航：
  1. 分裂国家罪与煽动/协助/教唆/资助分裂国家罪（第 20–21 条）
  2. 颠覆国家政权罪与煽动/协助/教唆/资助颠覆国家政权罪（第 22–23 条）及与第 20 条武力要件对照、量刑下限/上限倒挂与“情节一般”文义空白双候选解释精确分歧域证明
  3. 恐怖活动罪、恐怖活动组织、协助准备、宣扬煽动与香港本地反恐法保留条款（第 24–28 条）
  4. 勾结外国或者境外势力危害国家安全罪（双轨构造、第 2/3/5 项严重后果要件与境外共同犯罪）及第 30 条涉外从重处罚边界（第 29–30 条）
  5. 单位犯罪与吊销牌照、追缴没收、自首立功减免、非永久性居民驱逐出境与定罪即时丧失公职/参选资格（第 31–35 条）
- 共用计算口径与边界：
  - 刑期采用精确整数年（`minYears` / `maxYears`）与是否允许无期徒刑/拘役管制/财产刑的显性结构，不做天数近似。
  - 所有需外部司法认定的事实与情节采用三态 `CnLaw.Organization.FactStatus`，全部定理均全称展开输入要件与全部输出分量并同步刻画 `= .established` 与 `= .negated`（或 `Option` 三态）以锁定 `.undetermined` 不塌缩。
  - 严格遵守反隐藏冲突铁律：对第 20/22 条与第 21/23 条的量刑下限/上限倒挂以及第 21/23 条“情节严重 / 情节较轻”间未明列“其他情形/情节一般”的文本空白，均以纯内核定理显性证成并留交法学专家定性。
-/

namespace CnLaw.Semantics.Constitutional.HongKongNationalSecurity.OffencesAndPenalties

open CnLaw CnLaw.Organization CnLaw.LegalModel CnLaw.LawSource CnLaw.Interpretation

/-! ## 三值逻辑辅助引理 -/

@[legal_auxiliary "三值列表合取为 negated 的充要条件（数学锁定 undetermined 不塌缩）"]
private theorem all_eq_negated_iff : ∀ (xs : List FactStatus),
    FactStatus.all xs = .negated ↔ ∃ x ∈ xs, x = .negated
  | [] => by simp [FactStatus.all]
  | x :: xs => by
    simp only [FactStatus.all, List.mem_cons, exists_eq_or_imp]
    rw [← all_eq_negated_iff xs]
    cases x <;> cases FactStatus.all xs <;> simp [FactStatus.and]

@[legal_auxiliary "三值二元合取为 negated 的充要条件"]
private theorem and_eq_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值二元析取为 established 的充要条件"]
private theorem or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定为 established 的充要条件"]
private theorem not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值否定为 negated 的充要条件"]
private theorem not_eq_negated_iff (a : FactStatus) :
    a.not = .negated ↔ a = .established := by
  cases a <;> decide

/-! ## 公共法定刑区间表示 -/

/-- 法定财产刑要求类别（用于第 25、26、27 条明确规定的并处财产刑）。 -/
@[legal_model, legal_non_action] inductive PropertyPenaltyMode where
  | noneSpecified
  | mandatoryConfiscation
  | mandatoryFine
  | optionalFine
  | mandatoryFineOrConfiscation
  deriving DecidableEq, Repr

attribute [legal_auxiliary "用于表示第20–24、29条未在罪状款明文并处财产刑的状态"] PropertyPenaltyMode.noneSpecified

@[legal_model] def art25_27PropertyPenaltyModes : LegalModel (List PropertyPenaltyMode) :=
  (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 25 "1"
    "组织、领导恐怖活动组织的，即属犯罪，处无期徒刑或者十年以上有期徒刑，并处没收财产；积极参加的，处三年以上十年以下有期徒刑，并处罚金；其他参加的，处三年以下有期徒刑、拘役或者管制，可以并处罚金。").literalModel
    "第 25–27 条区分四类财产刑配置：并处没收财产、并处罚金、可以并处罚金、并处罚金或者没收财产。"
    "香港特区适用时按第 64 条转换“没收财产”与“罚金”对应本地术语。"
    [.mandatoryConfiscation, .mandatoryFine, .optionalFine, .mandatoryFineOrConfiscation]
    (supporting := [.related (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 26 "1"
      "为恐怖活动组织、恐怖活动人员、恐怖活动实施提供培训、武器、信息、资金、物资、劳务、运输、技术或者场所等支持、协助、便利，或者制造、非法管有爆炸性、毒害性、放射性、传染病病原体等物质以及以其他形式准备实施恐怖活动的，即属犯罪。情节严重的，处五年以上十年以下有期徒刑，并处罚金或者没收财产；其他情形，处五年以下有期徒刑、拘役或者管制，并处罚金。")
      "第 26 条第 1 款规定“并处罚金或者没收财产”。"])

@[legal_model] def art25_27PropertyPenaltyModesMapping : EnumerationMapping art25_27PropertyPenaltyModes :=
  art25_27PropertyPenaltyModes.mapAtoms
    [("并处没收财产", .mandatoryConfiscation),
     ("并处罚金", .mandatoryFine),
     ("可以并处罚金", .optionalFine),
     ("并处罚金或者没收财产", .mandatoryFineOrConfiscation)]

/-- 法定主刑与附加财产刑区间（精确整数年；`maxYears = none` 表示无期徒刑/十年以上无固定有期上限）。 -/
@[legal_model] structure SentenceBand where
  minYears : Nat
  maxYears : Option Nat
  allowsLife : Bool
  allowsDetentionOrControl : Bool
  propertyPenalty : PropertyPenaltyMode
  deriving DecidableEq, Repr

/-! ## 一、分裂国家罪与煽动/协助/教唆/资助分裂国家罪（第 20–21 条） -/

/-- 第 20 条第 1 款三项分裂国家行为目标。 -/
@[legal_model, legal_non_action] inductive SecessionAct where
  | separateTerritoryFromPrc
  | unlawfullyAlterLegalStatus
  | transferToForeignRule
  deriving DecidableEq, Repr

@[legal_model] def art20SecessionActs : LegalModel (List SecessionAct) :=
  (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 20 "1"
    "任何人组织、策划、实施或者参与实施以下旨在分裂国家、破坏国家统一行为之一的，不论是否使用武力或者以武力相威胁，即属犯罪：\n（一）将香港特别行政区或者中华人民共和国其他任何部分从中华人民共和国分离出去；\n（二）非法改变香港特别行政区或者中华人民共和国其他任何部分的法律地位；\n（三）将香港特别行政区或者中华人民共和国其他任何部分转归外国统治。").literalModel
    "第 20 条第 1 款明列三项分裂国家罪实行行为，明确不论是否使用武力或者以武力相威胁均构成犯罪。"
    "与第 22 条颠覆国家政权罪（要求以武力、威胁使用武力或者其他非法手段）形成显性文本差异。"
    [.separateTerritoryFromPrc, .unlawfullyAlterLegalStatus, .transferToForeignRule]

@[legal_model] def art20SecessionActsMapping : EnumerationMapping art20SecessionActs :=
  art20SecessionActs.mapAtoms
    [("将香港特别行政区或者中华人民共和国其他任何部分从中华人民共和国分离出去", .separateTerritoryFromPrc),
     ("非法改变香港特别行政区或者中华人民共和国其他任何部分的法律地位", .unlawfullyAlterLegalStatus),
     ("将香港特别行政区或者中华人民共和国其他任何部分转归外国统治", .transferToForeignRule)]

/-- 第 20 条第 2 款与第 22 条第 2 款共用的三档参与角色。 -/
@[legal_model, legal_non_action] inductive PrincipalRoleTier where
  | principalOrGrave
  | activeParticipant
  | otherParticipant
  deriving DecidableEq, Repr

@[legal_model] def art20RoleTiers : LegalModel (List PrincipalRoleTier) :=
  (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 20 "2"
    "犯前款罪，对首要分子或者罪行重大的，处无期徒刑或者十年以上有期徒刑；对积极参加的，处三年以上十年以下有期徒刑；对其他参加的，处三年以下有期徒刑、拘役或者管制。").literalModel
    "第 20 条第 2 款将分裂国家罪量刑分为首要分子或者罪行重大、积极参加、其他参加三档。"
    "“以上”“以下”按中国刑法通例含本数，临界年数（3 年、10 年）位于相邻两档衔接处。"
    [.principalOrGrave, .activeParticipant, .otherParticipant]

@[legal_model] def art20RoleTiersMapping : EnumerationMapping art20RoleTiers :=
  art20RoleTiers.mapAtoms
    [("首要分子或者罪行重大的", .principalOrGrave),
     ("积极参加的", .activeParticipant),
     ("其他参加的", .otherParticipant)]

@[legal_model] structure Art20Facts where
  organizesPlansCommitsOrParticipates : FactStatus
  aimsToSecedeOrUndermineUnity : FactStatus
  actCommitted : SecessionAct → FactStatus
  usesForceOrThreat : FactStatus

@[legal_model] def art20SecessionOffence : LegalModel (Art20Facts → FactStatus) :=
  art20SecessionActs.withExpected
    (fun f =>
      let _ := f.usesForceOrThreat
      let anyAct := art20SecessionActs.expected.foldr (fun a acc => (f.actCommitted a).or acc) .negated
      FactStatus.all [f.organizesPlansCommitsOrParticipates, f.aimsToSecedeOrUndermineUnity, anyAct])
    (conclusion := "实施三项明列行为之一且具有分裂国家、破坏国家统一故意，不论是否使用武力或以武力相威胁，即构成分裂国家罪。")
    (scopeNote := "仅刻画第 20 条第 1 款构罪要件；时间与空间效力须另依第 36–39 条核定。")

@[legal_model] def art20Sentencing : LegalModel (PrincipalRoleTier → SentenceBand) :=
  art20RoleTiers.withExpected
    (fun r => match r with
      | .principalOrGrave => ⟨10, none, true, false, .noneSpecified⟩
      | .activeParticipant => ⟨3, some 10, false, false, .noneSpecified⟩
      | .otherParticipant => ⟨0, some 3, false, true, .noneSpecified⟩)
    (conclusion := "分裂国家罪三档法定刑：首要分子/罪行重大为无期或 10 年以上；积极参加为 3–10 年；其他参加为 3 年以下、拘役或管制。")
    (scopeNote := "涉外串谋或接受支援时另依第 30 条从重处罚；符合第 33 条情形时可从轻减轻或免除。")

theorem art20_force_irrelevant (o aim : FactStatus) (act : SecessionAct → FactStatus) (f1 f2 : FactStatus) :
    art20SecessionOffence.expected ⟨o, aim, act, f1⟩ = art20SecessionOffence.expected ⟨o, aim, act, f2⟩ := rfl

theorem art20_secession_iff (f : Art20Facts) :
    (art20SecessionOffence.expected f = .established ↔
      f.organizesPlansCommitsOrParticipates = .established ∧
      f.aimsToSecedeOrUndermineUnity = .established ∧
      (f.actCommitted .separateTerritoryFromPrc = .established ∨
       f.actCommitted .unlawfullyAlterLegalStatus = .established ∨
       f.actCommitted .transferToForeignRule = .established)) ∧
    (art20SecessionOffence.expected f = .negated ↔
      f.organizesPlansCommitsOrParticipates = .negated ∨
      f.aimsToSecedeOrUndermineUnity = .negated ∨
      (f.actCommitted .separateTerritoryFromPrc = .negated ∧
       f.actCommitted .unlawfullyAlterLegalStatus = .negated ∧
       f.actCommitted .transferToForeignRule = .negated)) ∧
    art20Sentencing.expected .principalOrGrave = ⟨10, none, true, false, .noneSpecified⟩ ∧
    art20Sentencing.expected .activeParticipant = ⟨3, some 10, false, false, .noneSpecified⟩ ∧
    art20Sentencing.expected .otherParticipant = ⟨0, some 3, false, true, .noneSpecified⟩ := by
  refine ⟨?_, ?_, rfl, rfl, rfl⟩
  · change FactStatus.all [f.organizesPlansCommitsOrParticipates, f.aimsToSecedeOrUndermineUnity,
      (f.actCommitted .separateTerritoryFromPrc).or
        ((f.actCommitted .unlawfullyAlterLegalStatus).or
          ((f.actCommitted .transferToForeignRule).or .negated))] = .established ↔ _
    rw [FactStatus.all_eq_established_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, or_eq_established_iff]; simp
  · change FactStatus.all [f.organizesPlansCommitsOrParticipates, f.aimsToSecedeOrUndermineUnity,
      (f.actCommitted .separateTerritoryFromPrc).or
        ((f.actCommitted .unlawfullyAlterLegalStatus).or
          ((f.actCommitted .transferToForeignRule).or .negated))] = .negated ↔ _
    rw [all_eq_negated_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, FactStatus.or_eq_negated_iff]; simp

/-- 第 21、23 条煽动、协助、教唆、资助类犯罪的四种实行方式。 -/
@[legal_model, legal_non_action] inductive AccessoryMode where
  | inciting
  | assisting
  | abetting
  | financingWithMoneyOrProperty
  deriving DecidableEq, Repr

@[legal_model] def art21AccessoryModes : LegalModel (List AccessoryMode) :=
  (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 21 "1"
    "任何人煽动、协助、教唆、以金钱或者其他财物资助他人实施本法第二十条规定的犯罪的，即属犯罪。情节严重的，处五年以上十年以下有期徒刑；情节较轻的，处五年以下有期徒刑、拘役或者管制。").literalModel
    "第 21 条明列煽动、协助、教唆、以金钱或者其他财物资助四种独立入罪方式，量刑仅明列“情节严重”（5–10 年）与“情节较轻”（5 年以下、拘役或管制）。"
    "注意与第 24 条第 2 款、第 26 条第 1 款、第 27 条使用“其他情形”兜底不同，第 21 条与第 23 条未对既非“严重”又非“较轻”的中间“情节一般”作明文归类。"
    [.inciting, .assisting, .abetting, .financingWithMoneyOrProperty]

@[legal_model] def art21AccessoryModesMapping : EnumerationMapping art21AccessoryModes :=
  art21AccessoryModes.mapAtoms
    [("煽动", .inciting),
     ("协助", .assisting),
     ("教唆", .abetting),
     ("以金钱或者其他财物资助", .financingWithMoneyOrProperty)]

/-- 第 21、23 条情节分级；`ordinaryUnlisted` 显性刻画原文未明列的“情节一般”中间地带，避免隐蔽归类。 -/
@[legal_model, legal_non_action] inductive Art21Severity where
  | serious
  | minor
  | ordinaryUnlisted
  deriving DecidableEq, Repr

attribute [legal_auxiliary "第21、23条原文仅列“情节严重的”与“情节较轻的”而未如第24、26、27条使用“其他情形”，保留中间档以显性证明文本空白与双解释分歧"] Art21Severity.ordinaryUnlisted

@[legal_model] def art21ListedSeverities : LegalModel (List Art21Severity) :=
  art21AccessoryModes.withExpected [.serious, .minor]
    (conclusion := "第 21 条明列“情节严重的”与“情节较轻的”两档情节。")
    (scopeNote := "中间“情节一般”归属须交由司法实践或人大释法明确。")

@[legal_model] def art21ListedSeveritiesMapping : EnumerationMapping art21ListedSeverities :=
  art21ListedSeverities.mapAtoms
    [("情节严重的", .serious),
     ("情节较轻的", .minor)]

@[legal_model] structure Art21Facts where
  modePerformed : AccessoryMode → FactStatus
  targetsAnotherCommittingArt20 : FactStatus

@[legal_model] def art21IncitingSecessionOffence : LegalModel (Art21Facts → FactStatus) :=
  art21AccessoryModes.withExpected
    (fun f =>
      let anyMode := art21AccessoryModes.expected.foldr (fun m acc => (f.modePerformed m).or acc) .negated
      anyMode.and f.targetsAnotherCommittingArt20)
    (conclusion := "实施煽动、协助、教唆或财物资助之一且指向他人实施第 20 条分裂国家犯罪的，构成本罪。")
    (scopeNote := "量刑区间由 `art21Sentencing` 判定。")

theorem art21_inciting_secession_iff (f : Art21Facts) :
    (art21IncitingSecessionOffence.expected f = .established ↔
      (f.modePerformed .inciting = .established ∨
       f.modePerformed .assisting = .established ∨
       f.modePerformed .abetting = .established ∨
       f.modePerformed .financingWithMoneyOrProperty = .established) ∧
      f.targetsAnotherCommittingArt20 = .established) ∧
    (art21IncitingSecessionOffence.expected f = .negated ↔
      (f.modePerformed .inciting = .negated ∧
       f.modePerformed .assisting = .negated ∧
       f.modePerformed .abetting = .negated ∧
       f.modePerformed .financingWithMoneyOrProperty = .negated) ∨
      f.targetsAnotherCommittingArt20 = .negated) := by
  change (((f.modePerformed .inciting).or
      ((f.modePerformed .assisting).or
        ((f.modePerformed .abetting).or
          ((f.modePerformed .financingWithMoneyOrProperty).or .negated)))).and
      f.targetsAnotherCommittingArt20 = .established ↔ _) ∧
    (((f.modePerformed .inciting).or
      ((f.modePerformed .assisting).or
        ((f.modePerformed .abetting).or
          ((f.modePerformed .financingWithMoneyOrProperty).or .negated)))).and
      f.targetsAnotherCommittingArt20 = .negated ↔ _)
  exact ⟨by rw [FactStatus.and_eq_established_iff]; simp only [or_eq_established_iff]; simp,
         by rw [and_eq_negated_iff]; simp only [FactStatus.or_eq_negated_iff]; simp⟩

@[legal_model] def art21Sentencing : LegalModel (Art21Severity → Option SentenceBand) :=
  art21ListedSeverities.withExpected
    (fun s => match s with
      | .serious => some ⟨5, some 10, false, false, .noneSpecified⟩
      | .minor => some ⟨0, some 5, false, true, .noneSpecified⟩
      | .ordinaryUnlisted => none)
    (conclusion := "第 21 条情节严重处 5–10 年有期徒刑，情节较轻处 5 年以下、拘役或管制；未明列的“情节一般”在主模型返回 none 以防单边确定化。")
    (scopeNote := "下方并列两条 `.unverified` 候选解释证成中间情节精确分歧域，并证成与第 20 条第 2 款的量刑下限/上限倒挂。")

/-- 跨条文法定刑端点对照定理（第 20 条第 2 款 vs 第 21 条）：
1. 煽动/资助情节严重（第 21 条）法定最低刑 5 年严格高于实行分裂国家罪“积极参加”（第 20 条第 2 款）最低刑 3 年（两档 5–10 年与 3–10 年存在交集，端点差不推出个案必然倒挂）；
2. 煽动/资助情节较轻（第 21 条）法定最高刑 5 年严格高于实行分裂国家罪“其他参加”（第 20 条第 2 款）最高刑 3 年。 -/
theorem art20_art21_sentencing_floor_and_ceiling_inversion :
    ∃ b21s b21m,
      art21Sentencing.expected .serious = some b21s ∧
      art21Sentencing.expected .minor = some b21m ∧
      (art20Sentencing.expected .activeParticipant).minYears < b21s.minYears ∧
      (art20Sentencing.expected .otherParticipant).maxYears = some 3 ∧
      b21m.maxYears = some 5 :=
  ⟨⟨5, some 10, false, false, .noneSpecified⟩, ⟨0, some 5, false, true, .noneSpecified⟩,
    rfl, rfl, by decide, rfl, rfl⟩

/-- 针对第 21、23 条未明列“情节一般”的两条 `.unverified` 候选解释（均非重言式，供法学复核，不替代现行法定结论）：
- 存疑有利于被告读法（`inDubioMapsToMinorBand`）：凡未达到“情节严重”门槛的一般情节均落入低档（5 年以下、拘役或管制），对 `.serious` 返回 `false`。
- 严格重刑门槛读法（`elevatedMapsToMinorBand`）：仅明确“情节较轻”才入低档，一般情节因涉国家安全法益归入高档（5–10 年），对 `.serious` 与 `.ordinaryUnlisted` 均返回 `false`。 -/
@[legal_model] structure Art21MiddleReadingResult where
  inDubioMapsToMinorBand : Bool
  elevatedMapsToMinorBand : Bool
  deriving DecidableEq, Repr

@[legal_model] def art21MiddleSeverityReadings : LegalModel (Art21Severity → Art21MiddleReadingResult) :=
  art21ListedSeverities.withExpected
    (fun s => match s with
      | .serious => ⟨false, false⟩
      | .minor => ⟨true, true⟩
      | .ordinaryUnlisted => ⟨true, false⟩)
    (conclusion := "并列对比“情节一般”归入低档（存疑有利被告）与归入高档（从严适用）两种候选读法；二者在 `.serious` 均返回 false、在 `.minor` 均返回 true，精确分歧域当且仅当 `.ordinaryUnlisted`。")
    (scopeNote := "两者均标记为 `.unverified`，留交法学专家与判例复核定性。")

@[legal_auxiliary "第21/23条中间情节存疑有利被告候选解释（unverified）"]
def art21InDubioCandidate : Candidate Art21Severity where
  id := "cn_02_047_art21_middle_in_dubio_minor"
  provisionId := "cn_02_047#21.1"
  methods := [.literal, .systematic]
  basis := { kind := .statutoryText, sourceTitle := "香港国安法第21条、第23条与第26条“其他情形”措辞对照", effectiveDate := some 20200630 }
  status := .unverified
  applies := fun _ => True
  holds := fun s => (art21MiddleSeverityReadings.expected s).inDubioMapsToMinorBand = true

@[legal_auxiliary "第21/23条中间情节从严归入高档候选解释（unverified）"]
def art21ElevatedCandidate : Candidate Art21Severity where
  id := "cn_02_047_art21_middle_elevated"
  provisionId := "cn_02_047#21.1"
  methods := [.purposive]
  basis := { kind := .statutoryText, sourceTitle := "香港国安法第21条、第23条严格二元量刑读法", effectiveDate := some 20200630 }
  status := .unverified
  applies := fun _ => True
  holds := fun s => (art21MiddleSeverityReadings.expected s).elevatedMapsToMinorBand = true

theorem art21_middle_severity_disagreement :
    DisagreeOn (fun _ => True) art21InDubioCandidate.holds art21ElevatedCandidate.holds ∧
    (∀ s : Art21Severity,
      (art21InDubioCandidate.holds s ↔ ¬ art21ElevatedCandidate.holds s) ↔ s = .ordinaryUnlisted) ∧
    art21Sentencing.expected .ordinaryUnlisted = none ∧
    art21InDubioCandidate.status = .unverified ∧
    art21ElevatedCandidate.status = .unverified := by
  refine ⟨⟨.ordinaryUnlisted, trivial, Or.inl ⟨rfl, fun h => by cases h⟩⟩, ?_, rfl, rfl, rfl⟩
  intro s
  cases s <;>
  simp [art21InDubioCandidate, art21ElevatedCandidate, art21MiddleSeverityReadings, LegalModel.withExpected]

/-! ## 二、颠覆国家政权罪与煽动/协助/教唆/资助颠覆国家政权罪（第 22–23 条） -/

/-- 第 22 条第 1 款四项颠覆国家政权行为。 -/
@[legal_model, legal_non_action] inductive SubversionAct where
  | overthrowFundamentalSystem
  | overthrowCentralOrHksarOrgan
  | seriouslyInterfereWithLawfulFunctions
  | attackHksarOrganPremisesDisablingFunctions
  deriving DecidableEq, Repr

@[legal_model] def art22SubversionActs : LegalModel (List SubversionAct) :=
  (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 22 "1"
    "任何人组织、策划、实施或者参与实施以下以武力、威胁使用武力或者其他非法手段旨在颠覆国家政权行为之一的，即属犯罪：\n（一）推翻、破坏中华人民共和国宪法所确立的中华人民共和国根本制度；\n（二）推翻中华人民共和国中央政权机关或者香港特别行政区政权机关；\n（三）严重干扰、阻挠、破坏中华人民共和国中央政权机关或者香港特别行政区政权机关依法履行职能；\n（四）攻击、破坏香港特别行政区政权机关履职场所及其设施，致使其无法正常履行职能。").literalModel
    "第 22 条第 1 款明列四项颠覆国家政权行为，且明确要求“以武力、威胁使用武力或者其他非法手段”作为前置手段要件。"
    "若行为既无武力、无武力威胁亦非其他非法手段，则不构成第 22 条颠覆国家政权罪（与第 20 条分裂国家罪构成鲜明对比）。"
    [.overthrowFundamentalSystem, .overthrowCentralOrHksarOrgan,
     .seriouslyInterfereWithLawfulFunctions, .attackHksarOrganPremisesDisablingFunctions]

@[legal_model] def art22SubversionActsMapping : EnumerationMapping art22SubversionActs :=
  art22SubversionActs.mapAtoms
    [("推翻、破坏中华人民共和国宪法所确立的中华人民共和国根本制度", .overthrowFundamentalSystem),
     ("推翻中华人民共和国中央政权机关或者香港特别行政区政权机关", .overthrowCentralOrHksarOrgan),
     ("严重干扰、阻挠、破坏中华人民共和国中央政权机关或者香港特别行政区政权机关依法履行职能", .seriouslyInterfereWithLawfulFunctions),
     ("攻击、破坏香港特别行政区政权机关履职场所及其设施，致使其无法正常履行职能", .attackHksarOrganPremisesDisablingFunctions)]

@[legal_model] structure Art22Facts where
  organizesPlansCommitsOrParticipates : FactStatus
  usesForce : FactStatus
  threatensForce : FactStatus
  usesOtherUnlawfulMeans : FactStatus
  aimsToSubvertStatePower : FactStatus
  actCommitted : SubversionAct → FactStatus

@[legal_model] def art22SubversionOffence : LegalModel (Art22Facts → FactStatus) :=
  art22SubversionActs.withExpected
    (fun f =>
      let meansOk := (f.usesForce.or f.threatensForce).or f.usesOtherUnlawfulMeans
      let anyAct := art22SubversionActs.expected.foldr (fun a acc => (f.actCommitted a).or acc) .negated
      FactStatus.all [f.organizesPlansCommitsOrParticipates, meansOk, f.aimsToSubvertStatePower, anyAct])
    (conclusion := "颠覆国家政权罪须同时满足参与行为、武力/武力威胁/其他非法手段要件、颠覆国家政权目的以及四项明列行为之一。")
    (scopeNote := "第 22 条第 2 款三档量刑同第 20 条第 2 款。")

@[legal_model] def art22Sentencing : LegalModel (PrincipalRoleTier → SentenceBand) :=
  (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 22 "2"
    "犯前款罪，对首要分子或者罪行重大的，处无期徒刑或者十年以上有期徒刑；对积极参加的，处三年以上十年以下有期徒刑；对其他参加的，处三年以下有期徒刑、拘役或者管制。").literalModel
    "颠覆国家政权罪三档法定刑与第 20 条第 2 款结构一致。"
    "涉外串谋或支援适用第 30 条从重处罚。"
    art20Sentencing.expected

theorem art22_subversion_iff (f : Art22Facts) :
    (art22SubversionOffence.expected f = .established ↔
      f.organizesPlansCommitsOrParticipates = .established ∧
      (f.usesForce = .established ∨ f.threatensForce = .established ∨ f.usesOtherUnlawfulMeans = .established) ∧
      f.aimsToSubvertStatePower = .established ∧
      (f.actCommitted .overthrowFundamentalSystem = .established ∨
       f.actCommitted .overthrowCentralOrHksarOrgan = .established ∨
       f.actCommitted .seriouslyInterfereWithLawfulFunctions = .established ∨
       f.actCommitted .attackHksarOrganPremisesDisablingFunctions = .established)) ∧
    (art22SubversionOffence.expected f = .negated ↔
      f.organizesPlansCommitsOrParticipates = .negated ∨
      (f.usesForce = .negated ∧ f.threatensForce = .negated ∧ f.usesOtherUnlawfulMeans = .negated) ∨
      f.aimsToSubvertStatePower = .negated ∨
      (f.actCommitted .overthrowFundamentalSystem = .negated ∧
       f.actCommitted .overthrowCentralOrHksarOrgan = .negated ∧
       f.actCommitted .seriouslyInterfereWithLawfulFunctions = .negated ∧
       f.actCommitted .attackHksarOrganPremisesDisablingFunctions = .negated)) := by
  change (FactStatus.all [f.organizesPlansCommitsOrParticipates,
      (f.usesForce.or f.threatensForce).or f.usesOtherUnlawfulMeans,
      f.aimsToSubvertStatePower,
      (f.actCommitted .overthrowFundamentalSystem).or
        ((f.actCommitted .overthrowCentralOrHksarOrgan).or
          ((f.actCommitted .seriouslyInterfereWithLawfulFunctions).or
            ((f.actCommitted .attackHksarOrganPremisesDisablingFunctions).or .negated)))] = .established ↔ _) ∧
    (FactStatus.all [f.organizesPlansCommitsOrParticipates,
      (f.usesForce.or f.threatensForce).or f.usesOtherUnlawfulMeans,
      f.aimsToSubvertStatePower,
      (f.actCommitted .overthrowFundamentalSystem).or
        ((f.actCommitted .overthrowCentralOrHksarOrgan).or
          ((f.actCommitted .seriouslyInterfereWithLawfulFunctions).or
            ((f.actCommitted .attackHksarOrganPremisesDisablingFunctions).or .negated)))] = .negated ↔ _)
  constructor
  · rw [FactStatus.all_eq_established_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, or_eq_established_iff, or_assoc]; simp
  · rw [all_eq_negated_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, FactStatus.or_eq_negated_iff, and_assoc]; simp

/-- 跨条文构成要件对照定理：排除武力、武力威胁与其他非法手段时，第 22 条颠覆罪严格不成立（`.negated`），而第 20 条分裂罪仍可成立（`.established`）。 -/
theorem art20_vs_art22_unlawful_means_asymmetry :
    art20SecessionOffence.expected
      ⟨.established, .established, fun | .separateTerritoryFromPrc => .established | _ => .negated, .negated⟩ = .established ∧
    art22SubversionOffence.expected
      ⟨.established, .negated, .negated, .negated, .established, fun _ => .established⟩ = .negated :=
  ⟨rfl, rfl⟩

theorem art22_subversion_requires_unlawful_means (f : Art22Facts)
    (h1 : f.usesForce = .negated) (h2 : f.threatensForce = .negated) (h3 : f.usesOtherUnlawfulMeans = .negated) :
    art22SubversionOffence.expected f = .negated :=
  (art22_subversion_iff f).2.mpr (Or.inr (Or.inl ⟨h1, h2, h3⟩))

@[legal_model] structure Art23Facts where
  modePerformed : AccessoryMode → FactStatus
  targetsAnotherCommittingArt22 : FactStatus

@[legal_model] def art23IncitingSubversionOffence : LegalModel (Art23Facts → FactStatus) :=
  (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 23 "1"
    "任何人煽动、协助、教唆、以金钱或者其他财物资助他人实施本法第二十二条规定的犯罪的，即属犯罪。情节严重的，处五年以上十年以下有期徒刑；情节较轻的，处五年以下有期徒刑、拘役或者管制。").literalModel
    "煽动、协助、教唆或以金钱及其他财物资助他人实施第 22 条颠覆国家政权犯罪的，独立入罪，量刑区间同第 21 条。"
    "与第 22 条第 2 款存在与第 20/21 条完全相同的量刑下限/上限倒挂与“情节一般”未明列边界。"
    (fun f =>
      let anyMode := art21AccessoryModes.expected.foldr (fun m acc => (f.modePerformed m).or acc) .negated
      anyMode.and f.targetsAnotherCommittingArt22)

@[legal_model] def art23Sentencing : LegalModel (Art21Severity → Option SentenceBand) :=
  art23IncitingSubversionOffence.withExpected art21Sentencing.expected
    (conclusion := "第 23 条法定刑区间与第 21 条完全一致。")
    (scopeNote := "未明列“情节一般”保持 none，详见 `art21_middle_severity_disagreement`。")

theorem art22_art23_sentencing_inversion :
    ∃ b23s b23m,
      art23Sentencing.expected .serious = some b23s ∧
      art23Sentencing.expected .minor = some b23m ∧
      art23Sentencing.expected .ordinaryUnlisted = none ∧
      (art22Sentencing.expected .activeParticipant).minYears < b23s.minYears ∧
      (art22Sentencing.expected .otherParticipant).maxYears = some 3 ∧
      b23m.maxYears = some 5 :=
  ⟨⟨5, some 10, false, false, .noneSpecified⟩, ⟨0, some 5, false, true, .noneSpecified⟩,
    rfl, rfl, rfl, by decide, rfl, rfl⟩

/-- 第 20、21、22、23 条全档法定刑完整穷举等值定理（含第 21、23 条未明列“情节一般”档 `none`）：
将四条全部角色档与情节档的上下限、无期、拘役管制及财产刑字段逐一锁死，任何单档上限或下限偏移均无法通过编译。 -/
theorem art20_to_art23_all_tiers_exact_spec :
    (art20Sentencing.expected .principalOrGrave = ⟨10, none, true, false, .noneSpecified⟩) ∧
    (art20Sentencing.expected .activeParticipant = ⟨3, some 10, false, false, .noneSpecified⟩) ∧
    (art20Sentencing.expected .otherParticipant = ⟨0, some 3, false, true, .noneSpecified⟩) ∧
    (art21Sentencing.expected .serious = some ⟨5, some 10, false, false, .noneSpecified⟩) ∧
    (art21Sentencing.expected .minor = some ⟨0, some 5, false, true, .noneSpecified⟩) ∧
    (art21Sentencing.expected .ordinaryUnlisted = none) ∧
    (art22Sentencing.expected .principalOrGrave = ⟨10, none, true, false, .noneSpecified⟩) ∧
    (art22Sentencing.expected .activeParticipant = ⟨3, some 10, false, false, .noneSpecified⟩) ∧
    (art22Sentencing.expected .otherParticipant = ⟨0, some 3, false, true, .noneSpecified⟩) ∧
    (art23Sentencing.expected .serious = some ⟨5, some 10, false, false, .noneSpecified⟩) ∧
    (art23Sentencing.expected .minor = some ⟨0, some 5, false, true, .noneSpecified⟩) ∧
    (art23Sentencing.expected .ordinaryUnlisted = none) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem art23_inciting_subversion_iff (f : Art23Facts) :
    (art23IncitingSubversionOffence.expected f = .established ↔
      (f.modePerformed .inciting = .established ∨
       f.modePerformed .assisting = .established ∨
       f.modePerformed .abetting = .established ∨
       f.modePerformed .financingWithMoneyOrProperty = .established) ∧
      f.targetsAnotherCommittingArt22 = .established) ∧
    (art23IncitingSubversionOffence.expected f = .negated ↔
      (f.modePerformed .inciting = .negated ∧
       f.modePerformed .assisting = .negated ∧
       f.modePerformed .abetting = .negated ∧
       f.modePerformed .financingWithMoneyOrProperty = .negated) ∨
      f.targetsAnotherCommittingArt22 = .negated) := by
  change (((f.modePerformed .inciting).or
      ((f.modePerformed .assisting).or
        ((f.modePerformed .abetting).or
          ((f.modePerformed .financingWithMoneyOrProperty).or .negated)))).and
      f.targetsAnotherCommittingArt22 = .established ↔ _) ∧
    (((f.modePerformed .inciting).or
      ((f.modePerformed .assisting).or
        ((f.modePerformed .abetting).or
          ((f.modePerformed .financingWithMoneyOrProperty).or .negated)))).and
      f.targetsAnotherCommittingArt22 = .negated ↔ _)
  exact ⟨by rw [FactStatus.and_eq_established_iff]; simp only [or_eq_established_iff]; simp,
         by rw [and_eq_negated_iff]; simp only [FactStatus.or_eq_negated_iff]; simp⟩

/-! ## 三、恐怖活动罪及相关罪行（第 24–28 条） -/

/-- 第 24 条第 1 款五类恐怖活动行为。 -/
@[legal_model, legal_non_action] inductive TerroristAct where
  | seriousViolenceAgainstPersons
  | explosionArsonHazardousRelease
  | sabotagingTransportOrEnergyFacilities
  | disruptingPublicServiceControlSystems
  | otherDangerousMethodsEndangeringPublicSafety
  deriving DecidableEq, Repr

@[legal_model] def art24TerroristActs : LegalModel (List TerroristAct) :=
  (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 24 "1"
    "为胁迫中央人民政府、香港特别行政区政府或者国际组织或者威吓公众以图实现政治主张，组织、策划、实施、参与实施或者威胁实施以下造成或者意图造成严重社会危害的恐怖活动之一的，即属犯罪：\n（一）针对人的严重暴力；\n（二）爆炸、纵火或者投放毒害性、放射性、传染病病原体等物质；\n（三）破坏交通工具、交通设施、电力设备、燃气设备或者其他易燃易爆设备；\n（四）严重干扰、破坏水、电、燃气、交通、通讯、网络等公共服务和管理的电子控制系统；\n（五）以其他危险方法严重危害公众健康或者安全。").literalModel
    "第 24 条第 1 款明列五类恐怖活动行为，并要求具备特定政治胁迫/威吓目的以及造成或意图造成严重社会危害。"
    "注意包含“威胁实施”作为独立实行方式，但须同时具备“以图实现政治主张”的特定目的。"
    [.seriousViolenceAgainstPersons, .explosionArsonHazardousRelease,
     .sabotagingTransportOrEnergyFacilities, .disruptingPublicServiceControlSystems,
     .otherDangerousMethodsEndangeringPublicSafety]

@[legal_model] def art24TerroristActsMapping : EnumerationMapping art24TerroristActs :=
  art24TerroristActs.mapAtoms
    [("针对人的严重暴力", .seriousViolenceAgainstPersons),
     ("爆炸、纵火或者投放毒害性、放射性、传染病病原体等物质", .explosionArsonHazardousRelease),
     ("破坏交通工具、交通设施、电力设备、燃气设备或者其他易燃易爆设备", .sabotagingTransportOrEnergyFacilities),
     ("严重干扰、破坏水、电、燃气、交通、通讯、网络等公共服务和管理的电子控制系统", .disruptingPublicServiceControlSystems),
     ("以其他危险方法严重危害公众健康或者安全", .otherDangerousMethodsEndangeringPublicSafety)]

@[legal_model] structure Art24Facts where
  coercionOrIntimidationForPoliticalAgenda : FactStatus
  organizesPlansCommitsParticipatesOrThreatens : FactStatus
  causesOrIntendsSeriousSocialHarm : FactStatus
  actCommitted : TerroristAct → FactStatus
  causedSeriousInjuryDeathOrMajorPropertyLoss : FactStatus

@[legal_model] def art24TerroristOffenceAndBand : LegalModel (Art24Facts → FactStatus × Option SentenceBand) :=
  (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 24 "2"
    "犯前款罪，致人重伤、死亡或者使公私财产遭受重大损失的，处无期徒刑或者十年以上有期徒刑；其他情形，处三年以上十年以下有期徒刑。").literalModel
    "第一分量为第 24 条第 1 款构罪要件；第二分量为第 24 条第 2 款两档量刑（致重伤/死亡/重大财产损失处无期或 10 年以上；其他情形处 3–10 年；加重结果待核时返回 none）。"
    "注意本罪“其他情形”法定最低刑为 3 年有期徒刑，不设 3 年以下/拘役/管制档。"
    (fun f =>
      let anyAct := art24TerroristActs.expected.foldr (fun a acc => (f.actCommitted a).or acc) .negated
      let guilty := FactStatus.all [f.coercionOrIntimidationForPoliticalAgenda,
        f.organizesPlansCommitsParticipatesOrThreatens, f.causesOrIntendsSeriousSocialHarm, anyAct]
      let band := match guilty, f.causedSeriousInjuryDeathOrMajorPropertyLoss with
        | .established, .established => some ⟨10, none, true, false, .noneSpecified⟩
        | .established, .negated => some ⟨3, some 10, false, false, .noneSpecified⟩
        | _, _ => none
      (guilty, band))
    (supporting := [.related art24TerroristActs.reading.source "第 24 条第 1 款规定构罪要件。"])

theorem art24_other_circumstances_minimum_three_years (f : Art24Facts) :
    ((art24TerroristOffenceAndBand.expected f).1 = .established ↔
      f.coercionOrIntimidationForPoliticalAgenda = .established ∧
      f.organizesPlansCommitsParticipatesOrThreatens = .established ∧
      f.causesOrIntendsSeriousSocialHarm = .established ∧
      (f.actCommitted .seriousViolenceAgainstPersons = .established ∨
       f.actCommitted .explosionArsonHazardousRelease = .established ∨
       f.actCommitted .sabotagingTransportOrEnergyFacilities = .established ∨
       f.actCommitted .disruptingPublicServiceControlSystems = .established ∨
       f.actCommitted .otherDangerousMethodsEndangeringPublicSafety = .established)) ∧
    ((art24TerroristOffenceAndBand.expected f).1 = .negated ↔
      f.coercionOrIntimidationForPoliticalAgenda = .negated ∨
      f.organizesPlansCommitsParticipatesOrThreatens = .negated ∨
      f.causesOrIntendsSeriousSocialHarm = .negated ∨
      (f.actCommitted .seriousViolenceAgainstPersons = .negated ∧
       f.actCommitted .explosionArsonHazardousRelease = .negated ∧
       f.actCommitted .sabotagingTransportOrEnergyFacilities = .negated ∧
       f.actCommitted .disruptingPublicServiceControlSystems = .negated ∧
       f.actCommitted .otherDangerousMethodsEndangeringPublicSafety = .negated)) ∧
    ((art24TerroristOffenceAndBand.expected f).2 = some ⟨10, none, true, false, .noneSpecified⟩ ↔
      (art24TerroristOffenceAndBand.expected f).1 = .established ∧
      f.causedSeriousInjuryDeathOrMajorPropertyLoss = .established) ∧
    ((art24TerroristOffenceAndBand.expected f).2 = some ⟨3, some 10, false, false, .noneSpecified⟩ ↔
      (art24TerroristOffenceAndBand.expected f).1 = .established ∧
      f.causedSeriousInjuryDeathOrMajorPropertyLoss = .negated) ∧
    ((art24TerroristOffenceAndBand.expected f).2 = none ↔
      (art24TerroristOffenceAndBand.expected f).1 ≠ .established ∨
      f.causedSeriousInjuryDeathOrMajorPropertyLoss = .undetermined) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change FactStatus.all [f.coercionOrIntimidationForPoliticalAgenda,
      f.organizesPlansCommitsParticipatesOrThreatens, f.causesOrIntendsSeriousSocialHarm,
      (f.actCommitted .seriousViolenceAgainstPersons).or
        ((f.actCommitted .explosionArsonHazardousRelease).or
          ((f.actCommitted .sabotagingTransportOrEnergyFacilities).or
            ((f.actCommitted .disruptingPublicServiceControlSystems).or
              ((f.actCommitted .otherDangerousMethodsEndangeringPublicSafety).or .negated))))] = .established ↔ _
    rw [FactStatus.all_eq_established_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, or_eq_established_iff]; simp
  · change FactStatus.all [f.coercionOrIntimidationForPoliticalAgenda,
      f.organizesPlansCommitsParticipatesOrThreatens, f.causesOrIntendsSeriousSocialHarm,
      (f.actCommitted .seriousViolenceAgainstPersons).or
        ((f.actCommitted .explosionArsonHazardousRelease).or
          ((f.actCommitted .sabotagingTransportOrEnergyFacilities).or
            ((f.actCommitted .disruptingPublicServiceControlSystems).or
              ((f.actCommitted .otherDangerousMethodsEndangeringPublicSafety).or .negated))))] = .negated ↔ _
    rw [all_eq_negated_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, FactStatus.or_eq_negated_iff]; simp
  · change (match (art24TerroristOffenceAndBand.expected f).1, f.causedSeriousInjuryDeathOrMajorPropertyLoss with
      | .established, .established => some (SentenceBand.mk 10 none true false .noneSpecified)
      | .established, .negated => some (SentenceBand.mk 3 (some 10) false false .noneSpecified)
      | _, _ => none) = _ ↔ _
    cases (art24TerroristOffenceAndBand.expected f).1 <;> cases f.causedSeriousInjuryDeathOrMajorPropertyLoss <;> simp
  · change (match (art24TerroristOffenceAndBand.expected f).1, f.causedSeriousInjuryDeathOrMajorPropertyLoss with
      | .established, .established => some (SentenceBand.mk 10 none true false .noneSpecified)
      | .established, .negated => some (SentenceBand.mk 3 (some 10) false false .noneSpecified)
      | _, _ => none) = _ ↔ _
    cases (art24TerroristOffenceAndBand.expected f).1 <;> cases f.causedSeriousInjuryDeathOrMajorPropertyLoss <;> simp
  · change (match (art24TerroristOffenceAndBand.expected f).1, f.causedSeriousInjuryDeathOrMajorPropertyLoss with
      | .established, .established => some (SentenceBand.mk 10 none true false .noneSpecified)
      | .established, .negated => some (SentenceBand.mk 3 (some 10) false false .noneSpecified)
      | _, _ => none) = none ↔ _
    cases (art24TerroristOffenceAndBand.expected f).1 <;> cases f.causedSeriousInjuryDeathOrMajorPropertyLoss <;> simp

/-- 第 25 条恐怖活动组织角色分级。 -/
@[legal_model, legal_non_action] inductive TerroristOrgRole where
  | organizerOrLeader
  | activeParticipant
  | otherParticipant
  deriving DecidableEq, Repr

@[legal_model] def art25OrgRoles : LegalModel (List TerroristOrgRole) :=
  (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 25 "1"
    "组织、领导恐怖活动组织的，即属犯罪，处无期徒刑或者十年以上有期徒刑，并处没收财产；积极参加的，处三年以上十年以下有期徒刑，并处罚金；其他参加的，处三年以下有期徒刑、拘役或者管制，可以并处罚金。").literalModel
    "第 25 条第 1 款将恐怖活动组织罪分为组织/领导、积极参加、其他参加三档，并分别配置强制没收财产、强制罚金与可选罚金。"
    "恐怖活动组织定义由第 25 条第 2 款锚定第 24 条罪行。"
    [.organizerOrLeader, .activeParticipant, .otherParticipant]

@[legal_model] def art25OrgRolesMapping : EnumerationMapping art25OrgRoles :=
  art25OrgRoles.mapAtoms
    [("组织、领导恐怖活动组织的", .organizerOrLeader),
     ("积极参加的", .activeParticipant),
     ("其他参加的", .otherParticipant)]

@[legal_model] structure Art25Facts where
  orgCommitsOrIntendsOrAssistsArt24 : FactStatus
  role : TerroristOrgRole

@[legal_model] def art25TerroristOrgOffence : LegalModel (Art25Facts → FactStatus × Option SentenceBand) :=
  (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 25 "2"
    "本法所指的恐怖活动组织，是指实施或者意图实施本法第二十四条规定的恐怖活动罪行或者参与或者协助实施本法第二十四条规定的恐怖活动罪行的组织。").literalModel
    "组织须符合第 25 条第 2 款锚定第 24 条的恐怖活动组织定义，方按第 1 款对应角色适用含财产刑的法定刑。"
    "区别于第 20/22 条，本条前两档强制并处财产刑，第三档为“可以并处罚金”。"
    (fun f =>
      let band := match f.orgCommitsOrIntendsOrAssistsArt24 with
        | .established => some (match f.role with
          | .organizerOrLeader => ⟨10, none, true, false, .mandatoryConfiscation⟩
          | .activeParticipant => ⟨3, some 10, false, false, .mandatoryFine⟩
          | .otherParticipant => ⟨0, some 3, false, true, .optionalFine⟩)
        | _ => none
      (f.orgCommitsOrIntendsOrAssistsArt24, band))
    (supporting := [.related art25OrgRoles.reading.source "第 25 条第 1 款规定三档主刑与财产刑。"])

theorem art25_leader_mandatory_confiscation (f : Art25Facts) :
    (art25TerroristOrgOffence.expected f).1 = f.orgCommitsOrIntendsOrAssistsArt24 ∧
    (f.orgCommitsOrIntendsOrAssistsArt24 = .established →
      match f.role with
      | .organizerOrLeader =>
        (art25TerroristOrgOffence.expected f).2 = some ⟨10, none, true, false, .mandatoryConfiscation⟩
      | .activeParticipant =>
        (art25TerroristOrgOffence.expected f).2 = some ⟨3, some 10, false, false, .mandatoryFine⟩
      | .otherParticipant =>
        (art25TerroristOrgOffence.expected f).2 = some ⟨0, some 3, false, true, .optionalFine⟩) ∧
    (f.orgCommitsOrIntendsOrAssistsArt24 ≠ .established →
      (art25TerroristOrgOffence.expected f).2 = none) := by
  rcases f with ⟨org, role⟩
  refine ⟨rfl, ?_, ?_⟩
  · intro h; subst h; cases role <;> rfl
  · intro h; cases org with
    | established => exact absurd rfl h
    | negated => rfl
    | undetermined => rfl

@[legal_model] structure Art26Facts where
  providesSupportAssistFacility : FactStatus
  makesOrUnlawfullyPossessesHazardousOrPrepares : FactStatus
  circumstancesSerious : FactStatus
  alsoConstitutesOtherOffence : FactStatus
  otherOffenceMaxYears : Nat

@[legal_model] structure Art26Outcome where
  offenceEstablished : FactStatus
  art26Band : Option SentenceBand
  applyHeavierOtherOffence : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art26SupportingTerrorism : LegalModel (Art26Facts → Art26Outcome) :=
  (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 26 "2"
    "有前款行为，同时构成其他犯罪的，依照处罚较重的规定定罪处罚。").literalModel
    "提供支持协助便利或制造非法管有危险物质/其他准备行为即构罪（情节严重 5–10 年并处罚金或没收财产；其他情形 5 年以下/拘役/管制并处罚金）；同时构成其他犯罪的，择一重罪处罚。"
    "本条采用明确二分法（“情节严重的” / “其他情形”），无第 21/23 条的中间空白；重罪比较以法定最高刑年数作最小可比较示例，实务仍须综合主刑与附加刑判定。"
    (fun f =>
      let guilty := f.providesSupportAssistFacility.or f.makesOrUnlawfullyPossessesHazardousOrPrepares
      let band := match guilty, f.circumstancesSerious with
        | .established, .established => some ⟨5, some 10, false, false, .mandatoryFineOrConfiscation⟩
        | .established, .negated => some ⟨0, some 5, false, true, .mandatoryFine⟩
        | _, _ => none
      let art26Max := match f.circumstancesSerious with
        | .established => some 10
        | .negated => some 5
        | .undetermined => none
      let heavier := match guilty, f.alsoConstitutesOtherOffence, art26Max with
        | .established, .established, some m => FactStatus.ofBool (decide (m < f.otherOffenceMaxYears))
        | .negated, _, _ | _, .negated, _ => .negated
        | _, _, _ => .undetermined
      { offenceEstablished := guilty, art26Band := band, applyHeavierOtherOffence := heavier })
    (supporting := [.related (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 26 "1"
      "为恐怖活动组织、恐怖活动人员、恐怖活动实施提供培训、武器、信息、资金、物资、劳务、运输、技术或者场所等支持、协助、便利，或者制造、非法管有爆炸性、毒害性、放射性、传染病病原体等物质以及以其他形式准备实施恐怖活动的，即属犯罪。情节严重的，处五年以上十年以下有期徒刑，并处罚金或者没收财产；其他情形，处五年以下有期徒刑、拘役或者管制，并处罚金。")
      "第 26 条第 1 款规定支持协助准备恐怖活动罪及两档量刑。"])

theorem art26_concurrence_heavier_offence_selected (f : Art26Facts) :
    ((art26SupportingTerrorism.expected f).offenceEstablished = .established ↔
      f.providesSupportAssistFacility = .established ∨
      f.makesOrUnlawfullyPossessesHazardousOrPrepares = .established) ∧
    ((art26SupportingTerrorism.expected f).offenceEstablished = .negated ↔
      f.providesSupportAssistFacility = .negated ∧
      f.makesOrUnlawfullyPossessesHazardousOrPrepares = .negated) ∧
    ((art26SupportingTerrorism.expected f).art26Band = some ⟨5, some 10, false, false, .mandatoryFineOrConfiscation⟩ ↔
      (art26SupportingTerrorism.expected f).offenceEstablished = .established ∧ f.circumstancesSerious = .established) ∧
    ((art26SupportingTerrorism.expected f).art26Band = some ⟨0, some 5, false, true, .mandatoryFine⟩ ↔
      (art26SupportingTerrorism.expected f).offenceEstablished = .established ∧ f.circumstancesSerious = .negated) ∧
    ((art26SupportingTerrorism.expected f).art26Band = none ↔
      (art26SupportingTerrorism.expected f).offenceEstablished ≠ .established ∨ f.circumstancesSerious = .undetermined) ∧
    ((art26SupportingTerrorism.expected f).applyHeavierOtherOffence = .established ↔
      (art26SupportingTerrorism.expected f).offenceEstablished = .established ∧
      f.alsoConstitutesOtherOffence = .established ∧
      ((f.circumstancesSerious = .established ∧ 10 < f.otherOffenceMaxYears) ∨
       (f.circumstancesSerious = .negated ∧ 5 < f.otherOffenceMaxYears))) ∧
    ((art26SupportingTerrorism.expected f).applyHeavierOtherOffence = .negated ↔
      (art26SupportingTerrorism.expected f).offenceEstablished = .negated ∨
      f.alsoConstitutesOtherOffence = .negated ∨
      ((art26SupportingTerrorism.expected f).offenceEstablished = .established ∧
       f.alsoConstitutesOtherOffence = .established ∧
       ((f.circumstancesSerious = .established ∧ f.otherOffenceMaxYears ≤ 10) ∨
        (f.circumstancesSerious = .negated ∧ f.otherOffenceMaxYears ≤ 5)))) := by
  refine ⟨or_eq_established_iff _ _, FactStatus.or_eq_negated_iff _ _, ?_, ?_, ?_, ?_, ?_⟩
  · change (match (art26SupportingTerrorism.expected f).offenceEstablished, f.circumstancesSerious with
      | .established, .established => some (SentenceBand.mk 5 (some 10) false false .mandatoryFineOrConfiscation)
      | .established, .negated => some (SentenceBand.mk 0 (some 5) false true .mandatoryFine)
      | _, _ => none) = _ ↔ _
    cases (art26SupportingTerrorism.expected f).offenceEstablished <;> cases f.circumstancesSerious <;> simp
  · change (match (art26SupportingTerrorism.expected f).offenceEstablished, f.circumstancesSerious with
      | .established, .established => some (SentenceBand.mk 5 (some 10) false false .mandatoryFineOrConfiscation)
      | .established, .negated => some (SentenceBand.mk 0 (some 5) false true .mandatoryFine)
      | _, _ => none) = _ ↔ _
    cases (art26SupportingTerrorism.expected f).offenceEstablished <;> cases f.circumstancesSerious <;> simp
  · change (match (art26SupportingTerrorism.expected f).offenceEstablished, f.circumstancesSerious with
      | .established, .established => some (SentenceBand.mk 5 (some 10) false false .mandatoryFineOrConfiscation)
      | .established, .negated => some (SentenceBand.mk 0 (some 5) false true .mandatoryFine)
      | _, _ => none) = none ↔ _
    cases (art26SupportingTerrorism.expected f).offenceEstablished <;> cases f.circumstancesSerious <;> simp
  · change (match (art26SupportingTerrorism.expected f).offenceEstablished, f.alsoConstitutesOtherOffence,
      (match f.circumstancesSerious with | .established => some 10 | .negated => some 5 | .undetermined => none) with
      | .established, .established, some m => FactStatus.ofBool (decide (m < f.otherOffenceMaxYears))
      | .negated, _, _ | _, .negated, _ => .negated
      | _, _, _ => .undetermined) = .established ↔ _
    cases (art26SupportingTerrorism.expected f).offenceEstablished <;>
    cases f.alsoConstitutesOtherOffence <;>
    cases f.circumstancesSerious <;>
    (try simp [FactStatus.ofBool]) <;>
    (try (by_cases h : 10 < f.otherOffenceMaxYears <;> simp [h])) <;>
    (try (by_cases h : 5 < f.otherOffenceMaxYears <;> simp [h]))
  · change (match (art26SupportingTerrorism.expected f).offenceEstablished, f.alsoConstitutesOtherOffence,
      (match f.circumstancesSerious with | .established => some 10 | .negated => some 5 | .undetermined => none) with
      | .established, .established, some m => FactStatus.ofBool (decide (m < f.otherOffenceMaxYears))
      | .negated, _, _ | _, .negated, _ => .negated
      | _, _, _ => .undetermined) = .negated ↔ _
    cases (art26SupportingTerrorism.expected f).offenceEstablished <;>
    cases f.alsoConstitutesOtherOffence <;>
    cases f.circumstancesSerious <;>
    (try simp [FactStatus.ofBool]) <;>
    (try (by_cases h : 10 < f.otherOffenceMaxYears <;> simp [h, Nat.le_of_not_lt])) <;>
    (try (by_cases h : 5 < f.otherOffenceMaxYears <;> simp [h, Nat.le_of_not_lt]))

@[legal_model] structure Art27Facts where
  advocatesTerrorism : FactStatus
  incitesTerroristActivity : FactStatus
  circumstancesSerious : FactStatus

@[legal_model] def art27AdvocatingTerrorism : LegalModel (Art27Facts → FactStatus × Option SentenceBand) :=
  (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 27 "1"
    "宣扬恐怖主义、煽动实施恐怖活动的，即属犯罪。情节严重的，处五年以上十年以下有期徒刑，并处罚金或者没收财产；其他情形，处五年以下有期徒刑、拘役或者管制，并处罚金。").literalModel
    "宣扬恐怖主义或煽动实施恐怖活动即构罪，按情节严重（5–10 年并处罚金或没收财产）与其他情形（5 年以下/拘役/管制并处罚金）两档量刑。"
    "采用“其他情形”兜底，不存在中间空白。"
    (fun f =>
      let guilty := f.advocatesTerrorism.or f.incitesTerroristActivity
      let band := match guilty, f.circumstancesSerious with
        | .established, .established => some ⟨5, some 10, false, false, .mandatoryFineOrConfiscation⟩
        | .established, .negated => some ⟨0, some 5, false, true, .mandatoryFine⟩
        | _, _ => none
      (guilty, band))

theorem art27_advocating_iff (f : Art27Facts) :
    ((art27AdvocatingTerrorism.expected f).1 = .established ↔
      f.advocatesTerrorism = .established ∨ f.incitesTerroristActivity = .established) ∧
    ((art27AdvocatingTerrorism.expected f).1 = .negated ↔
      f.advocatesTerrorism = .negated ∧ f.incitesTerroristActivity = .negated) ∧
    ((art27AdvocatingTerrorism.expected f).2 = some ⟨5, some 10, false, false, .mandatoryFineOrConfiscation⟩ ↔
      (art27AdvocatingTerrorism.expected f).1 = .established ∧ f.circumstancesSerious = .established) ∧
    ((art27AdvocatingTerrorism.expected f).2 = some ⟨0, some 5, false, true, .mandatoryFine⟩ ↔
      (art27AdvocatingTerrorism.expected f).1 = .established ∧ f.circumstancesSerious = .negated) ∧
    ((art27AdvocatingTerrorism.expected f).2 = none ↔
      (art27AdvocatingTerrorism.expected f).1 ≠ .established ∨ f.circumstancesSerious = .undetermined) := by
  refine ⟨or_eq_established_iff _ _, FactStatus.or_eq_negated_iff _ _, ?_, ?_, ?_⟩
  · change (match (art27AdvocatingTerrorism.expected f).1, f.circumstancesSerious with
      | .established, .established => some (SentenceBand.mk 5 (some 10) false false .mandatoryFineOrConfiscation)
      | .established, .negated => some (SentenceBand.mk 0 (some 5) false true .mandatoryFine)
      | _, _ => none) = _ ↔ _
    cases (art27AdvocatingTerrorism.expected f).1 <;> cases f.circumstancesSerious <;> simp
  · change (match (art27AdvocatingTerrorism.expected f).1, f.circumstancesSerious with
      | .established, .established => some (SentenceBand.mk 5 (some 10) false false .mandatoryFineOrConfiscation)
      | .established, .negated => some (SentenceBand.mk 0 (some 5) false true .mandatoryFine)
      | _, _ => none) = _ ↔ _
    cases (art27AdvocatingTerrorism.expected f).1 <;> cases f.circumstancesSerious <;> simp
  · change (match (art27AdvocatingTerrorism.expected f).1, f.circumstancesSerious with
      | .established, .established => some (SentenceBand.mk 5 (some 10) false false .mandatoryFineOrConfiscation)
      | .established, .negated => some (SentenceBand.mk 0 (some 5) false true .mandatoryFine)
      | _, _ => none) = none ↔ _
    cases (art27AdvocatingTerrorism.expected f).1 <;> cases f.circumstancesSerious <;> simp

@[legal_model] structure Art28SavingsFacts where
  otherHkTerrorismOffencePresent : FactStatus
  assetFreezeUnderHkLaw : FactStatus

@[legal_model] def art28HkTerrorismLawSavings : LegalModel (Art28SavingsFacts → FactStatus × FactStatus) :=
  (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 28 "1"
    "本节规定不影响依据香港特别行政区法律对其他形式的恐怖活动犯罪追究刑事责任并采取冻结财产等措施。").literalModel
    "第三章第三节不排除依香港特区其他法律（如《联合国（反恐怖主义措施）条例》）追究其他恐怖活动犯罪刑责及冻结财产等措施。"
    "为保留条款，不创设新罪名。"
    (fun f => (f.otherHkTerrorismOffencePresent, f.assetFreezeUnderHkLaw))

theorem art28_savings_preserves_hk_law (f : Art28SavingsFacts) :
    art28HkTerrorismLawSavings.expected f = (f.otherHkTerrorismOffencePresent, f.assetFreezeUnderHkLaw) := rfl

/-! ## 四、勾结外国或者境外势力危害国家安全罪与涉外从重处罚（第 29–30 条） -/

/-- 第 29 条第 1 款后段五项勾结境外势力行为；其中第（二）（三）（五）项明文附加“并可能造成严重后果”要件，第（一）（四）项未附该措辞。 -/
@[legal_model, legal_non_action] inductive CollusionEnumeratedAct where
  | wageWarOrForceAgainstSovereignty
  | seriouslyObstructLawOrPolicy
  | rigOrUndermineHksarElections
  | imposeSanctionsBlockadeOrHostileAction
  | unlawfullyProvokeHatredAgainstGov
  deriving DecidableEq, Repr

@[legal_model] def art29CollusionActs : LegalModel (List CollusionEnumeratedAct) :=
  (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 29 "1"
    "为外国或者境外机构、组织、人员窃取、刺探、收买、非法提供涉及国家安全的国家秘密或者情报的；请求外国或者境外机构、组织、人员实施，与外国或者境外机构、组织、人员串谋实施，或者直接或者间接接受外国或者境外机构、组织、人员的指使、控制、资助或者其他形式的支援实施以下行为之一的，均属犯罪：\n（一）对中华人民共和国发动战争，或者以武力或者武力相威胁，对中华人民共和国主权、统一和领土完整造成严重危害；\n（二）对香港特别行政区政府或者中央人民政府制定和执行法律、政策进行严重阻挠并可能造成严重后果；\n（三）对香港特别行政区选举进行操控、破坏并可能造成严重后果；\n（四）对香港特别行政区或者中华人民共和国进行制裁、封锁或者采取其他敌对行动；\n（五）通过各种非法方式引发香港特别行政区居民对中央人民政府或者香港特别行政区政府的憎恨并可能造成严重后果。").literalModel
    "第 29 条第 1 款包含两轨：前段为涉外窃取/刺探/收买/非法提供涉及国家安全的国家秘密或情报；后段为请求/串谋/接受境外指使控制资助支援实施五项明列行为之一，其中第（二）（三）（五）项要求“并可能造成严重后果”。"
    "精确刻画五项行为中严重后果可能性的差异化法定要件，不将第（四）项制裁封锁敌对行动擅自添设额外前提。"
    [.wageWarOrForceAgainstSovereignty, .seriouslyObstructLawOrPolicy,
     .rigOrUndermineHksarElections, .imposeSanctionsBlockadeOrHostileAction,
     .unlawfullyProvokeHatredAgainstGov]

@[legal_model] def art29CollusionActsMapping : EnumerationMapping art29CollusionActs :=
  art29CollusionActs.mapAtoms
    [("对中华人民共和国发动战争，或者以武力或者武力相威胁，对中华人民共和国主权、统一和领土完整造成严重危害", .wageWarOrForceAgainstSovereignty),
     ("对香港特别行政区政府或者中央人民政府制定和执行法律、政策进行严重阻挠并可能造成严重后果", .seriouslyObstructLawOrPolicy),
     ("对香港特别行政区选举进行操控、破坏并可能造成严重后果", .rigOrUndermineHksarElections),
     ("对香港特别行政区或者中华人民共和国进行制裁、封锁或者采取其他敌对行动", .imposeSanctionsBlockadeOrHostileAction),
     ("通过各种非法方式引发香港特别行政区居民对中央人民政府或者香港特别行政区政府的憎恨并可能造成严重后果", .unlawfullyProvokeHatredAgainstGov)]

@[legal_model] structure Art29Facts where
  espionageForForeignActor : FactStatus
  foreignNexusRequestConspireOrSupport : FactStatus
  actCommitted : CollusionEnumeratedAct → FactStatus
  mayCauseSeriousConsequence : FactStatus
  offenceGrave : FactStatus
  involvesExternalEntityOrPerson : FactStatus

@[legal_model] structure Art29Outcome where
  offenceEstablished : FactStatus
  sentenceBand : Option SentenceBand
  externalActorsJointOffender : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art29CollusionOffence : LegalModel (Art29Facts → Art29Outcome) :=
  (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 29 "2"
    "犯前款罪，处三年以上十年以下有期徒刑；罪行重大的，处无期徒刑或者十年以上有期徒刑。").literalModel
    "双轨任一成立即构罪：普通情形处 3–10 年，罪行重大处无期或 10 年以上；第 29 条第 3 款规定涉及的境外机构、组织、人员按共同犯罪定罪处刑。"
    "第（二）（三）（五）项严格联结 `mayCauseSeriousConsequence`；境外机构在域外管辖衔接上的第 38 条文义分歧另见 `JurisdictionAndProcedure.lean`。"
    (fun f =>
      let actQualifies (a : CollusionEnumeratedAct) : FactStatus :=
        match a with
        | .wageWarOrForceAgainstSovereignty | .imposeSanctionsBlockadeOrHostileAction => f.actCommitted a
        | .seriouslyObstructLawOrPolicy | .rigOrUndermineHksarElections | .unlawfullyProvokeHatredAgainstGov =>
          (f.actCommitted a).and f.mayCauseSeriousConsequence
      let trackB := f.foreignNexusRequestConspireOrSupport.and
        (art29CollusionActs.expected.foldr (fun a acc => (actQualifies a).or acc) .negated)
      let guilty := f.espionageForForeignActor.or trackB
      let band := match guilty, f.offenceGrave with
        | .established, .established => some ⟨10, none, true, false, .noneSpecified⟩
        | .established, .negated => some ⟨3, some 10, false, false, .noneSpecified⟩
        | _, _ => none
      let joint := guilty.and f.involvesExternalEntityOrPerson
      { offenceEstablished := guilty, sentenceBand := band, externalActorsJointOffender := joint })
    (supporting := [
      .related art29CollusionActs.reading.source "第 29 条第 1 款双轨罪状。",
      .related (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 29 "3"
        "本条第一款规定涉及的境外机构、组织、人员，按共同犯罪定罪处刑。")
        "第 29 条第 3 款境外机构、组织、人员按共同犯罪定罪处刑。"])

theorem art29_item4_sanctions_no_serious_consequence_prong :
    (art29CollusionOffence.expected
      ⟨.negated, .established,
       fun | .imposeSanctionsBlockadeOrHostileAction => .established | _ => .negated,
       .negated, .negated, .established⟩) =
      ⟨.established, some ⟨3, some 10, false, false, .noneSpecified⟩, .established⟩ := rfl

theorem art29_item2_obstruction_requires_serious_consequence :
    (art29CollusionOffence.expected
      ⟨.negated, .established,
       fun | .seriouslyObstructLawOrPolicy => .established | _ => .negated,
       .negated, .negated, .established⟩).offenceEstablished = .negated := rfl

theorem art29_universal_band_and_joint_offender (f : Art29Facts) :
    ((art29CollusionOffence.expected f).offenceEstablished = .established ↔
      f.espionageForForeignActor = .established ∨
      (f.foreignNexusRequestConspireOrSupport = .established ∧
       (f.actCommitted .wageWarOrForceAgainstSovereignty = .established ∨
        (f.actCommitted .seriouslyObstructLawOrPolicy = .established ∧ f.mayCauseSeriousConsequence = .established) ∨
        (f.actCommitted .rigOrUndermineHksarElections = .established ∧ f.mayCauseSeriousConsequence = .established) ∨
        f.actCommitted .imposeSanctionsBlockadeOrHostileAction = .established ∨
        (f.actCommitted .unlawfullyProvokeHatredAgainstGov = .established ∧ f.mayCauseSeriousConsequence = .established)))) ∧
    ((art29CollusionOffence.expected f).offenceEstablished = .negated ↔
      f.espionageForForeignActor = .negated ∧
      (f.foreignNexusRequestConspireOrSupport = .negated ∨
       (f.actCommitted .wageWarOrForceAgainstSovereignty = .negated ∧
        (f.actCommitted .seriouslyObstructLawOrPolicy = .negated ∨ f.mayCauseSeriousConsequence = .negated) ∧
        (f.actCommitted .rigOrUndermineHksarElections = .negated ∨ f.mayCauseSeriousConsequence = .negated) ∧
        f.actCommitted .imposeSanctionsBlockadeOrHostileAction = .negated ∧
        (f.actCommitted .unlawfullyProvokeHatredAgainstGov = .negated ∨ f.mayCauseSeriousConsequence = .negated)))) ∧
    ((art29CollusionOffence.expected f).sentenceBand = some ⟨10, none, true, false, .noneSpecified⟩ ↔
      (art29CollusionOffence.expected f).offenceEstablished = .established ∧ f.offenceGrave = .established) ∧
    ((art29CollusionOffence.expected f).sentenceBand = some ⟨3, some 10, false, false, .noneSpecified⟩ ↔
      (art29CollusionOffence.expected f).offenceEstablished = .established ∧ f.offenceGrave = .negated) ∧
    ((art29CollusionOffence.expected f).sentenceBand = none ↔
      (art29CollusionOffence.expected f).offenceEstablished ≠ .established ∨ f.offenceGrave = .undetermined) ∧
    (art29CollusionOffence.expected f).externalActorsJointOffender =
      (art29CollusionOffence.expected f).offenceEstablished.and f.involvesExternalEntityOrPerson := by
  refine ⟨?_, ?_, ?_, ?_, ?_, rfl⟩
  · change f.espionageForForeignActor.or (f.foreignNexusRequestConspireOrSupport.and
      ((f.actCommitted .wageWarOrForceAgainstSovereignty).or
        (((f.actCommitted .seriouslyObstructLawOrPolicy).and f.mayCauseSeriousConsequence).or
          (((f.actCommitted .rigOrUndermineHksarElections).and f.mayCauseSeriousConsequence).or
            ((f.actCommitted .imposeSanctionsBlockadeOrHostileAction).or
              (((f.actCommitted .unlawfullyProvokeHatredAgainstGov).and f.mayCauseSeriousConsequence).or .negated)))))) = .established ↔ _
    simp only [or_eq_established_iff, FactStatus.and_eq_established_iff]; simp
  · change f.espionageForForeignActor.or (f.foreignNexusRequestConspireOrSupport.and
      ((f.actCommitted .wageWarOrForceAgainstSovereignty).or
        (((f.actCommitted .seriouslyObstructLawOrPolicy).and f.mayCauseSeriousConsequence).or
          (((f.actCommitted .rigOrUndermineHksarElections).and f.mayCauseSeriousConsequence).or
            ((f.actCommitted .imposeSanctionsBlockadeOrHostileAction).or
              (((f.actCommitted .unlawfullyProvokeHatredAgainstGov).and f.mayCauseSeriousConsequence).or .negated)))))) = .negated ↔ _
    simp only [FactStatus.or_eq_negated_iff, and_eq_negated_iff]; simp
  · change (match (art29CollusionOffence.expected f).offenceEstablished, f.offenceGrave with
      | .established, .established => some (SentenceBand.mk 10 none true false .noneSpecified)
      | .established, .negated => some (SentenceBand.mk 3 (some 10) false false .noneSpecified)
      | _, _ => none) = _ ↔ _
    cases (art29CollusionOffence.expected f).offenceEstablished <;> cases f.offenceGrave <;> simp
  · change (match (art29CollusionOffence.expected f).offenceEstablished, f.offenceGrave with
      | .established, .established => some (SentenceBand.mk 10 none true false .noneSpecified)
      | .established, .negated => some (SentenceBand.mk 3 (some 10) false false .noneSpecified)
      | _, _ => none) = _ ↔ _
    cases (art29CollusionOffence.expected f).offenceEstablished <;> cases f.offenceGrave <;> simp
  · change (match (art29CollusionOffence.expected f).offenceEstablished, f.offenceGrave with
      | .established, .established => some (SentenceBand.mk 10 none true false .noneSpecified)
      | .established, .negated => some (SentenceBand.mk 3 (some 10) false false .noneSpecified)
      | _, _ => none) = none ↔ _
    cases (art29CollusionOffence.expected f).offenceEstablished <;> cases f.offenceGrave <;> simp

/-- 第 30 条涉外从重处罚目标罪行枚举（仅限定第 20 条与第 22 条）。 -/
@[legal_model, legal_non_action] inductive Art30TargetOffence where
  | art20Secession
  | art22Subversion
  | otherNslOffence
  deriving DecidableEq, Repr

attribute [legal_auxiliary "第30条仅明列第20条与第22条，保留其他国安罪行构造子以显性证明从重条款的法定适用边界"] Art30TargetOffence.otherNslOffence

@[legal_model] def art30ListedTargets : LegalModel (List Art30TargetOffence) :=
  (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 30 "1"
    "为实施本法第二十条、第二十二条规定的犯罪，与外国或者境外机构、组织、人员串谋，或者直接或者间接接受外国或者境外机构、组织、人员的指使、控制、资助或者其他形式的支援的，依照本法第二十条、第二十二条的规定从重处罚。").literalModel
    "第 30 条涉外从重处罚仅适用于为实施第 20 条分裂国家罪或第 22 条颠覆国家政权罪的情形。"
    "不自动扩张适用于第 21、23、24–27 条。"
    [.art20Secession, .art22Subversion]

@[legal_model] def art30ListedTargetsMapping : EnumerationMapping art30ListedTargets :=
  art30ListedTargets.mapAtoms
    [("本法第二十条", .art20Secession),
     ("第二十二条", .art22Subversion)]

@[legal_model] structure Art30Facts where
  target : Art30TargetOffence
  conspiresWithOrAcceptsSupportFromForeignActor : FactStatus

@[legal_model] def art30Aggravation : LegalModel (Art30Facts → FactStatus) :=
  art30ListedTargets.withExpected
    (fun f =>
      match f.target with
      | .art20Secession | .art22Subversion => f.conspiresWithOrAcceptsSupportFromForeignActor
      | .otherNslOffence => .negated)
    (conclusion := "仅当目标罪行为第 20 条或第 22 条且存在涉外串谋或接受境外指使控制资助支援时，适用第 30 条从重处罚。")
    (scopeNote := "其他罪行不适用本条自动从重。")

theorem art30_scoped_strictly_to_art20_art22 (c : FactStatus) :
    art30Aggravation.expected ⟨.art20Secession, c⟩ = c ∧
    art30Aggravation.expected ⟨.art22Subversion, c⟩ = c ∧
    art30Aggravation.expected ⟨.otherNslOffence, c⟩ = .negated :=
  ⟨rfl, rfl, rfl⟩

/-! ## 五、其他处罚规定：单位责任、没收、减免、驱逐出境与丧失公职资格（第 31–35 条） -/

@[legal_model] structure Art31CorporateFacts where
  isCompanyGroupLegalOrUnincorporatedOrg : FactStatus
  committedNslOffence : FactStatus
  criminallyPunishedForNslOffence : FactStatus

@[legal_model] def art31CorporateLiability : LegalModel (Art31CorporateFacts → FactStatus × FactStatus) :=
  (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 31 "1"
    "公司、团体等法人或者非法人组织实施本法规定的犯罪的，对该组织判处罚金。").literalModel
    "第一分量为第 31 条第 1 款对组织判处罚金；第二分量为第 31 条第 2 款因犯本法罪行受刑事处罚时强制责令暂停运作或吊销执照/营业许可证（第 64 条对应取消注册/豁免或牌照）。"
    "两款均为强制性法律后果（“判处罚金”“应责令”）。"
    (fun f =>
      (f.isCompanyGroupLegalOrUnincorporatedOrg.and f.committedNslOffence,
       f.isCompanyGroupLegalOrUnincorporatedOrg.and f.criminallyPunishedForNslOffence))
    (supporting := [.related (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 31 "2"
      "公司、团体等法人或者非法人组织因犯本法规定的罪行受到刑事处罚的，应责令其暂停运作或者吊销其执照或者营业许可证。")
      "第 31 条第 2 款规定暂停运作或吊销执照/营业许可证。"])

theorem art31_corporate_liability_iff (f : Art31CorporateFacts) :
    ((art31CorporateLiability.expected f).1 = .established ↔
      f.isCompanyGroupLegalOrUnincorporatedOrg = .established ∧ f.committedNslOffence = .established) ∧
    ((art31CorporateLiability.expected f).1 = .negated ↔
      f.isCompanyGroupLegalOrUnincorporatedOrg = .negated ∨ f.committedNslOffence = .negated) ∧
    ((art31CorporateLiability.expected f).2 = .established ↔
      f.isCompanyGroupLegalOrUnincorporatedOrg = .established ∧ f.criminallyPunishedForNslOffence = .established) ∧
    ((art31CorporateLiability.expected f).2 = .negated ↔
      f.isCompanyGroupLegalOrUnincorporatedOrg = .negated ∨ f.criminallyPunishedForNslOffence = .negated) :=
  ⟨FactStatus.and_eq_established_iff _ _, and_eq_negated_iff _ _,
   FactStatus.and_eq_established_iff _ _, and_eq_negated_iff _ _⟩

@[legal_model] structure Art32ConfiscationFacts where
  isUnlawfulProceedsFromNslCrime : FactStatus
  isFundsOrToolsUsedOrIntendedForNslCrime : FactStatus

@[legal_model] def art32MandatoryConfiscation : LegalModel (Art32ConfiscationFacts → FactStatus) :=
  (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 32 "1"
    "因实施本法规定的犯罪而获得的资助、收益、报酬等违法所得以及用于或者意图用于犯罪的资金和工具，应当予以追缴、没收。").literalModel
    "违法所得（资助、收益、报酬等）或用于/意图用于本法犯罪的资金和工具，任一成立即应当予以追缴、没收。"
    "覆盖“意图用于犯罪”的资金和工具，不以犯罪既遂为限。"
    (fun f => f.isUnlawfulProceedsFromNslCrime.or f.isFundsOrToolsUsedOrIntendedForNslCrime)

theorem art32_confiscation_iff (f : Art32ConfiscationFacts) :
    (art32MandatoryConfiscation.expected f = .established ↔
      f.isUnlawfulProceedsFromNslCrime = .established ∨
      f.isFundsOrToolsUsedOrIntendedForNslCrime = .established) ∧
    (art32MandatoryConfiscation.expected f = .negated ↔
      f.isUnlawfulProceedsFromNslCrime = .negated ∧
      f.isFundsOrToolsUsedOrIntendedForNslCrime = .negated) :=
  ⟨or_eq_established_iff _ _, FactStatus.or_eq_negated_iff _ _⟩

/-- 第 33 条第 1 款三项从轻、减轻或免除处罚法定情形。 -/
@[legal_model, legal_non_action] inductive Art33MitigationGround where
  | voluntaryAbandonmentOrEffectivePrevention
  | voluntarySurrenderAndTruthfulConfession
  | verifiedReportingOrKeyClues
  deriving DecidableEq, Repr

@[legal_model] def art33MitigationGrounds : LegalModel (List Art33MitigationGround) :=
  (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 33 "1"
    "有以下情形的，对有关犯罪行为人、犯罪嫌疑人、被告人可以从轻、减轻处罚；犯罪较轻的，可以免除处罚：\n（一）在犯罪过程中，自动放弃犯罪或者自动有效地防止犯罪结果发生的；\n（二）自动投案，如实供述自己的罪行的；\n（三）揭发他人犯罪行为，查证属实，或者提供重要线索得以侦破其他案件的。").literalModel
    "第 33 条第 1 款列举中止、自首、立功三类可以从轻、减轻（犯罪较轻时可以免除）处罚的情形。"
    "第 33 条第 2 款将采取强制措施后如实供述机关未掌握的本人犯有“本法规定的其他罪行”拟制为第（二）项。"
    [.voluntaryAbandonmentOrEffectivePrevention, .voluntarySurrenderAndTruthfulConfession,
     .verifiedReportingOrKeyClues]

@[legal_model] def art33MitigationGroundsMapping : EnumerationMapping art33MitigationGrounds :=
  art33MitigationGrounds.mapAtoms
    [("在犯罪过程中，自动放弃犯罪或者自动有效地防止犯罪结果发生的", .voluntaryAbandonmentOrEffectivePrevention),
     ("自动投案，如实供述自己的罪行的", .voluntarySurrenderAndTruthfulConfession),
     ("揭发他人犯罪行为，查证属实，或者提供重要线索得以侦破其他案件的", .verifiedReportingOrKeyClues)]

@[legal_model] structure Art33Facts where
  groundMet : Art33MitigationGround → FactStatus
  underCoerciveMeasures : FactStatus
  confessesUnmasteredOffence : FactStatus
  confessedOffenceIsOtherNslCrime : FactStatus
  offenceRelativelyMinor : FactStatus

@[legal_model] structure Art33Outcome where
  mayMitigateOrReduce : FactStatus
  mayExempt : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art33MitigationAndExemption : LegalModel (Art33Facts → Art33Outcome) :=
  (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 33 "2"
    "被采取强制措施的犯罪嫌疑人、被告人如实供述执法、司法机关未掌握的本人犯有本法规定的其他罪行的，按前款第二项规定处理。").literalModel
    "满足第 1 款三项情形之一，或满足第 2 款（被采取强制措施 + 如实供述机关未掌握的本人其他本法罪行）时，可以从轻、减轻处罚；仅当同时满足“犯罪较轻”时方可免除处罚。"
    "第 2 款明确限定供述对象为机关“未掌握”且系“本法规定的其他罪行”，供述已掌握罪行或非本法罪行不触发第 2 款准自首。"
    (fun f =>
      let p1 := art33MitigationGrounds.expected.foldr (fun g acc => (f.groundMet g).or acc) .negated
      let p2 := FactStatus.all [f.underCoerciveMeasures, f.confessesUnmasteredOffence, f.confessedOffenceIsOtherNslCrime]
      let eligible := p1.or p2
      { mayMitigateOrReduce := eligible
        mayExempt := eligible.and f.offenceRelativelyMinor })
    (supporting := [.related art33MitigationGrounds.reading.source "第 33 条第 1 款三项情形及犯罪较轻免除门槛。"])

theorem art33_exemption_requires_minor_offence (f : Art33Facts) :
    ((art33MitigationAndExemption.expected f).mayMitigateOrReduce = .established ↔
      (f.groundMet .voluntaryAbandonmentOrEffectivePrevention = .established ∨
       f.groundMet .voluntarySurrenderAndTruthfulConfession = .established ∨
       f.groundMet .verifiedReportingOrKeyClues = .established) ∨
      (f.underCoerciveMeasures = .established ∧
       f.confessesUnmasteredOffence = .established ∧
       f.confessedOffenceIsOtherNslCrime = .established)) ∧
    ((art33MitigationAndExemption.expected f).mayMitigateOrReduce = .negated ↔
      (f.groundMet .voluntaryAbandonmentOrEffectivePrevention = .negated ∧
       f.groundMet .voluntarySurrenderAndTruthfulConfession = .negated ∧
       f.groundMet .verifiedReportingOrKeyClues = .negated) ∧
      (f.underCoerciveMeasures = .negated ∨
       f.confessesUnmasteredOffence = .negated ∨
       f.confessedOffenceIsOtherNslCrime = .negated)) ∧
    ((art33MitigationAndExemption.expected f).mayExempt = .established ↔
      (art33MitigationAndExemption.expected f).mayMitigateOrReduce = .established ∧
      f.offenceRelativelyMinor = .established) ∧
    ((art33MitigationAndExemption.expected f).mayExempt = .negated ↔
      (art33MitigationAndExemption.expected f).mayMitigateOrReduce = .negated ∨
      f.offenceRelativelyMinor = .negated) := by
  refine ⟨?_, ?_, FactStatus.and_eq_established_iff _ _, and_eq_negated_iff _ _⟩
  · change (((f.groundMet .voluntaryAbandonmentOrEffectivePrevention).or
        ((f.groundMet .voluntarySurrenderAndTruthfulConfession).or
          ((f.groundMet .verifiedReportingOrKeyClues).or .negated))).or
        (FactStatus.all [f.underCoerciveMeasures, f.confessesUnmasteredOffence, f.confessedOffenceIsOtherNslCrime])) = .established ↔ _
    rw [or_eq_established_iff, FactStatus.all_eq_established_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, or_eq_established_iff, or_assoc]; simp
  · change (((f.groundMet .voluntaryAbandonmentOrEffectivePrevention).or
        ((f.groundMet .voluntarySurrenderAndTruthfulConfession).or
          ((f.groundMet .verifiedReportingOrKeyClues).or .negated))).or
        (FactStatus.all [f.underCoerciveMeasures, f.confessesUnmasteredOffence, f.confessedOffenceIsOtherNslCrime])) = .negated ↔ _
    rw [FactStatus.or_eq_negated_iff, all_eq_negated_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, FactStatus.or_eq_negated_iff, and_assoc]; simp

theorem art33_p2_excludes_non_nsl_or_known_offence :
    (art33MitigationAndExemption.expected
      ⟨fun _ => .negated, .established, .established, .negated, .established⟩).mayMitigateOrReduce = .negated := rfl

@[legal_model] structure Art34DeportationFacts where
  isHkPermanentResident : FactStatus
  committedNslCrime : FactStatus
  violatedNslWithoutCriminalProsecution : FactStatus

@[legal_model] def art34Deportation : LegalModel (Art34DeportationFacts → FactStatus) :=
  (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 34 "1"
    "不具有香港特别行政区永久性居民身份的人实施本法规定的犯罪的，可以独立适用或者附加适用驱逐出境。").literalModel
    "仅不具有香港特区永久性居民身份的人，在实施本法犯罪（第 1 款）或违反本法但因任何原因不追究刑责（第 2 款）时，方可适用驱逐出境；香港永久性居民严格排除适用本条驱逐出境。"
    "本条为裁量授权（“可以”），具体驱逐执行依香港入境条例办理。"
    (fun f => f.isHkPermanentResident.not.and (f.committedNslCrime.or f.violatedNslWithoutCriminalProsecution))
    (supporting := [.related (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 34 "2"
      "不具有香港特别行政区永久性居民身份的人违反本法规定，因任何原因不对其追究刑事责任的，也可以驱逐出境。")
      "第 34 条第 2 款规定未追刑责时仍可驱逐出境。"])

theorem art34_permanent_resident_immune_from_deportation (c v : FactStatus) :
    art34Deportation.expected ⟨.established, c, v⟩ = .negated := rfl

theorem art34_non_permanent_resident_deportation_iff (f : Art34DeportationFacts) :
    (art34Deportation.expected f = .established ↔
      f.isHkPermanentResident = .negated ∧
      (f.committedNslCrime = .established ∨ f.violatedNslWithoutCriminalProsecution = .established)) ∧
    (art34Deportation.expected f = .negated ↔
      f.isHkPermanentResident = .established ∨
      (f.committedNslCrime = .negated ∧ f.violatedNslWithoutCriminalProsecution = .negated)) := by
  change (f.isHkPermanentResident.not.and (f.committedNslCrime.or f.violatedNslWithoutCriminalProsecution) = .established ↔ _) ∧
    (f.isHkPermanentResident.not.and (f.committedNslCrime.or f.violatedNslWithoutCriminalProsecution) = .negated ↔ _)
  exact ⟨by rw [FactStatus.and_eq_established_iff, not_eq_established_iff, or_eq_established_iff],
         by rw [and_eq_negated_iff, not_eq_negated_iff, FactStatus.or_eq_negated_iff]⟩

/-- 第 35 条第 1 款经法院判决犯危害国家安全罪行后丧失资格的四类参选/公职范围与五类在任即时丧职人员。 -/
@[legal_model, legal_non_action] inductive Art35IncumbentOffice where
  | legCoMember
  | govOfficialAndCivilServant
  | exCoMember
  | judgeOrJudicialOfficer
  | districtCouncillor
  deriving DecidableEq, Repr

@[legal_model] def art35IncumbentOffices : LegalModel (List Art35IncumbentOffice) :=
  (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 35 "1"
    "任何人经法院判决犯危害国家安全罪行的，即丧失作为候选人参加香港特别行政区举行的立法会、区议会选举或者出任香港特别行政区任何公职或者行政长官选举委员会委员的资格；曾经宣誓或者声明拥护中华人民共和国香港特别行政区基本法、效忠中华人民共和国香港特别行政区的立法会议员、政府官员及公务人员、行政会议成员、法官及其他司法人员、区议员，即时丧失该等职务，并丧失参选或者出任上述职务的资格。").literalModel
    "第 35 条第 1 款明确经法院判决犯危害国家安全罪行即丧失参选及公职资格，且五类曾经宣誓或声明的在任公职人员即时丧失现职及未来资格。"
    "注意原文未对丧失资格设定固定年限（无明确恢复期限），实务中与香港本地选举条例年限规定的衔接留交法学复核。"
    [.legCoMember, .govOfficialAndCivilServant, .exCoMember, .judgeOrJudicialOfficer, .districtCouncillor]

@[legal_model] def art35IncumbentOfficesMapping : EnumerationMapping art35IncumbentOffices :=
  art35IncumbentOffices.mapAtoms
    [("立法会议员", .legCoMember),
     ("政府官员及公务人员", .govOfficialAndCivilServant),
     ("行政会议成员", .exCoMember),
     ("法官及其他司法人员", .judgeOrJudicialOfficer),
     ("区议员", .districtCouncillor)]

@[legal_model] structure Art35Facts where
  convictedByCourtOfNsOffence : FactStatus
  previouslySworeOrDeclaredAllegiance : FactStatus
  holdsListedIncumbentOfficeStatus : FactStatus
  holdsIncumbentOffice : Option Art35IncumbentOffice

@[legal_model] structure Art35Outcome where
  losesCandidacyAndPublicOfficeEligibility : FactStatus
  immediatelyLosesIncumbentOffice : FactStatus
  declarationByResponsibleBodyTriggered : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art35DisqualificationAndLossOfOffice : LegalModel (Art35Facts → Art35Outcome) :=
  (SourceText.inEdition ⟨"cn_02_047", "2020-06-30"⟩ 35 "2"
    "前款规定资格或者职务的丧失，由负责组织、管理有关选举或者公职任免的机构宣布。").literalModel
    "经法院判决犯危害国家安全罪行即丧失参选及公职资格并触发主管机构宣布；若同时为曾经宣誓/声明且确证担任五类在任职务之一的人员，则即时丧失该等职务；在任状态未查清时即时失职输出保持 `.undetermined`。"
    "未作法院定罪判决前不触发第 35 条（与第 5 条第 2 款无罪推定一致）；通过 `holdsListedIncumbentOfficeStatus` 严格区分“确无在任职务（`.negated`）”与“在任情况尚未查清（`.undetermined`）”。"
    (fun f =>
      let inc := match f.holdsIncumbentOffice with
        | some o => f.holdsListedIncumbentOfficeStatus.and (FactStatus.ofBool (art35IncumbentOffices.expected.contains o))
        | none => match f.holdsListedIncumbentOfficeStatus with
          | .negated => .negated
          | .undetermined => .undetermined
          | .established => .undetermined
      let lossOffice := FactStatus.all [f.convictedByCourtOfNsOffence, f.previouslySworeOrDeclaredAllegiance, inc]
      { losesCandidacyAndPublicOfficeEligibility := f.convictedByCourtOfNsOffence
        immediatelyLosesIncumbentOffice := lossOffice
        declarationByResponsibleBodyTriggered := f.convictedByCourtOfNsOffence })
    (supporting := [.related art35IncumbentOffices.reading.source "第 35 条第 1 款资格与职务即时丧失要件。"])

theorem art35_requires_court_conviction (sworn incStatus : FactStatus) (off : Option Art35IncumbentOffice) :
    art35DisqualificationAndLossOfOffice.expected ⟨.negated, sworn, incStatus, off⟩ = ⟨.negated, .negated, .negated⟩ := rfl

theorem art35_sworn_incumbent_loses_office_on_conviction (o : Art35IncumbentOffice) :
    art35DisqualificationAndLossOfOffice.expected ⟨.established, .established, .established, some o⟩ =
      ⟨.established, .established, .established⟩ ∧
    art35DisqualificationAndLossOfOffice.expected ⟨.established, .established, .negated, none⟩ =
      ⟨.established, .negated, .established⟩ ∧
    art35DisqualificationAndLossOfOffice.expected ⟨.established, .established, .undetermined, none⟩ =
      ⟨.established, .undetermined, .established⟩ := by
  cases o <;> exact ⟨rfl, rfl, rfl⟩

theorem art35_universal_outcome_fields (f : Art35Facts) :
    (art35DisqualificationAndLossOfOffice.expected f).losesCandidacyAndPublicOfficeEligibility = f.convictedByCourtOfNsOffence ∧
    (art35DisqualificationAndLossOfOffice.expected f).declarationByResponsibleBodyTriggered = f.convictedByCourtOfNsOffence ∧
    ((art35DisqualificationAndLossOfOffice.expected f).immediatelyLosesIncumbentOffice = .established ↔
      f.convictedByCourtOfNsOffence = .established ∧
      f.previouslySworeOrDeclaredAllegiance = .established ∧
      f.holdsListedIncumbentOfficeStatus = .established ∧
      f.holdsIncumbentOffice.isSome = true) ∧
    ((art35DisqualificationAndLossOfOffice.expected f).immediatelyLosesIncumbentOffice = .negated ↔
      f.convictedByCourtOfNsOffence = .negated ∨
      f.previouslySworeOrDeclaredAllegiance = .negated ∨
      f.holdsListedIncumbentOfficeStatus = .negated) := by
  rcases f with ⟨c, s, st, off⟩
  refine ⟨rfl, rfl, ?_, ?_⟩
  · cases off with
    | none =>
      cases st <;> cases c <;> cases s <;> decide
    | some o =>
      have hmem : art35IncumbentOffices.expected.contains o = true := by cases o <;> decide
      change FactStatus.all [c, s, st.and (FactStatus.ofBool (art35IncumbentOffices.expected.contains o))] = .established ↔ _
      rw [hmem, FactStatus.all_eq_established_iff]
      simp [FactStatus.ofBool, FactStatus.and_established]
  · cases off with
    | none =>
      cases st <;> cases c <;> cases s <;> decide
    | some o =>
      have hmem : art35IncumbentOffices.expected.contains o = true := by cases o <;> decide
      change FactStatus.all [c, s, st.and (FactStatus.ofBool (art35IncumbentOffices.expected.contains o))] = .negated ↔ _
      rw [hmem, all_eq_negated_iff]
      simp [FactStatus.ofBool, FactStatus.and_established, eq_comm]

/-! ## 六、匿名临界回归样例 -/

example :
    art34Deportation.expected ⟨.negated, .negated, .established⟩ = .established := rfl

example :
    art34Deportation.expected ⟨.undetermined, .established, .negated⟩ = .undetermined := rfl

example :
    (art33MitigationAndExemption.expected
      ⟨fun _ => .negated, .established, .established, .established, .negated⟩) =
      ⟨.established, .negated⟩ := rfl

end CnLaw.Semantics.Constitutional.HongKongNationalSecurity.OffencesAndPenalties
