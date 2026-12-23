import CnLaw.Semantics.Constitutional.MacaoBasicLaw.Common

/-!
# 《中华人民共和国澳门特别行政区基本法》第三章：居民的基本权利和义务（第 24–44 条）

- **正式法名**：中华人民共和国澳门特别行政区基本法（全国目录 `cn_02_024`）
- **版本与施行日期**：1993-03-31 通过并公布，1999-12-20 施行
- **已建模条款**：第 24 条至第 44 条（共 21 条）
- **阅读导航**：
  1. 第 24 条：澳门永久性居民六项法定资格（含连续通常居住满 7 年、未满 18 周岁精确整数界限）与非永久性居民，以及第（六）项仅指向第（五）项父母的文本边界定理；
  2. 第 25 条：法律面前一律平等与十项禁止歧视事由；
  3. 第 26 条：澳门永久性居民的选举权与被选举权；
  4. 第 27–39 条：言论新闻结社罢工等九项自由、人身自由与人身保护令、罪刑法定与无罪推定、人格尊严与隐私、住宅不受侵犯、通讯自由秘密及法定检查例外、迁徙出入境自由与有效旅行证件出境免特批、宗教信仰自由、职业自由、诉诸法院与行政诉讼、学术文化自由、婚姻家庭与妇女未成年人老年人残疾人保护、社会福利与劳工退休保障；
  5. 第 40 条：两大国际人权公约与国际劳工公约适用规定及权利限制“依法规定 + 不抵触第一款”双重门槛；
  6. 第 41–44 条：法律保障的其他权利自由、葡萄牙后裔居民利益与习俗保护、非居民依法享有本章权利自由、居民及其他人的守法义务。
- **待法学复核边界提示**：
  - 第 24 条第 2 款第（六）项字面仅覆盖“第（五）项所列永久性居民”在澳门出生的未满 18 周岁子女，未将第（一）至（四）项永久性居民在澳门所生非中国籍/非葡籍未成年子女纳入第（六）项；实务上须结合澳门特别行政区第 8/1999 号法律《澳门特别行政区永久性居民及居留权法律》统筹评估，本模型如实证明基本法文本层面的范围不对称。
-/

namespace CnLaw.Semantics.Constitutional.MacaoBasicLaw.FundamentalRights

open CnLaw CnLaw.Organization CnLaw.LegalModel
open CnLaw.Semantics.Constitutional.MacaoBasicLaw.Common

/-! ## 第 24 条：永久性居民六项类别与非永久性居民 -/

/-- 第 24 条第 2 款明列的六类澳门永久性居民项别，及第 4 款非永久性居民。 -/
@[legal_model, legal_non_action] inductive Art24ResidentCategory where
  | chineseBornInMacaoOrChildAbroad      -- 第（一）项
  | chineseSevenYearsOrChildAfterPr      -- 第（二）项
  | portugueseBornInMacaoPermanentHome   -- 第（三）项
  | portugueseSevenYearsPermanentHome    -- 第（四）项
  | otherSevenYearsPermanentHome         -- 第（五）项
  | minorChildBornInMacaoOfItem5         -- 第（六）项
  | nonPermanentResident                 -- 非永久性居民
  deriving DecidableEq, Repr

@[legal_model] def art24ResidentCategories : LegalModel (List Art24ResidentCategory) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 24) "2" "澳门特别行政区永久性居民为：\n（一）在澳门特别行政区成立以前或以后在澳门出生的中国公民及其在澳门以外所生的中国籍子女；\n（二）在澳门特别行政区成立以前或以后在澳门通常居住连续七年以上的中国公民及在其成为永久性居民后在澳门以外所生的中国籍子女；\n（三）在澳门特别行政区成立以前或以后在澳门出生并以澳门为永久居住地的葡萄牙人；\n（四）在澳门特别行政区成立以前或以后在澳门通常居住连续七年以上并以澳门为永久居住地的葡萄牙人；\n（五）在澳门特别行政区成立以前或以后在澳门通常居住连续七年以上并以澳门为永久居住地的其他人；\n（六）第（五）项所列永久性居民在澳门特别行政区成立以前或以后在澳门出生的未满十八周岁的子女。")
    "第24条将澳门居民分为第2款六项永久性居民与第4款非永久性居民。"
    "永久性居民享有居留权并有资格领取永久性居民身份证；非永久性居民有资格依法领取澳门居民身份证但无居留权。"
    [.chineseBornInMacaoOrChildAbroad, .chineseSevenYearsOrChildAfterPr,
     .portugueseBornInMacaoPermanentHome, .portugueseSevenYearsPermanentHome,
     .otherSevenYearsPermanentHome, .minorChildBornInMacaoOfItem5, .nonPermanentResident]
    (methods := [.literal, .systematic])
    (supporting := [
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 24) "1" "澳门特别行政区居民，简称澳门居民，包括永久性居民和非永久性居民。")
        "第24条第1款确立两分法。",
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 24) "3" "以上居民在澳门特别行政区享有居留权并有资格领取澳门特别行政区永久性居民身份证。")
        "第24条第3款规定居留权与永久性居民身份证资格。",
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 24) "4" "澳门特别行政区非永久性居民为：有资格依照澳门特别行政区法律领取澳门居民身份证，但没有居留权的人。")
        "第24条第4款界定非永久性居民。"
    ])

@[legal_model] def art24ResidentCategoriesMap :
    LegalModel.EnumerationMapping art24ResidentCategories :=
  art24ResidentCategories.mapAtoms [
    ("在澳门特别行政区成立以前或以后在澳门出生的中国公民及其在澳门以外所生的中国籍子女",
      .chineseBornInMacaoOrChildAbroad),
    ("在澳门特别行政区成立以前或以后在澳门通常居住连续七年以上的中国公民及在其成为永久性居民后在澳门以外所生的中国籍子女",
      .chineseSevenYearsOrChildAfterPr),
    ("在澳门特别行政区成立以前或以后在澳门出生并以澳门为永久居住地的葡萄牙人",
      .portugueseBornInMacaoPermanentHome),
    ("在澳门特别行政区成立以前或以后在澳门通常居住连续七年以上并以澳门为永久居住地的葡萄牙人",
      .portugueseSevenYearsPermanentHome),
    ("在澳门特别行政区成立以前或以后在澳门通常居住连续七年以上并以澳门为永久居住地的其他人",
      .otherSevenYearsPermanentHome),
    ("第（五）项所列永久性居民在澳门特别行政区成立以前或以后在澳门出生的未满十八周岁的子女",
      .minorChildBornInMacaoOfItem5),
    ("非永久性居民", .nonPermanentResident)
  ]

/-- 第 24 条第 2 款永久性居民资格审查的精确输入事实。
`continuousOrdinaryYears` 以整年表示已核定的连续通常居住年数（`≥ 7` 满足“连续七年以上”）；
`ageYears` 表示已核定的周岁年龄（`< 18` 满足“未满十八周岁”）。 -/
@[legal_model] structure Art24PermanentResidentFacts where
  isChineseCitizen : FactStatus
  isPortuguese : FactStatus
  bornInMacao : FactStatus
  bornOutsideMacaoToItem1Parent : FactStatus
  bornOutsideMacaoToItem2ParentAfterPr : FactStatus
  continuousOrdinaryYears : Option Nat
  macaoIsPermanentHome : FactStatus
  parentIsItem5Pr : FactStatus
  ageYears : Option Nat
  deriving DecidableEq, Repr

/-- 第 24 条第 2 款六项永久性居民资格综合判定（强克林三态）。 -/
@[legal_model] def art24IsPermanentResident :
    LegalModel (Art24PermanentResidentFacts → FactStatus) :=
  art24ResidentCategories.withExpected
    (fun f =>
      let sevenYears : FactStatus :=
        match f.continuousOrdinaryYears with
        | some y => FactStatus.ofBool (decide (7 ≤ y))
        | none => .undetermined
      let under18 : FactStatus :=
        match f.ageYears with
        | some a => FactStatus.ofBool (decide (a < 18))
        | none => .undetermined
      let item1 := FactStatus.and f.isChineseCitizen
        (FactStatus.or f.bornInMacao f.bornOutsideMacaoToItem1Parent)
      let item2 := FactStatus.and f.isChineseCitizen
        (FactStatus.or sevenYears f.bornOutsideMacaoToItem2ParentAfterPr)
      let item3 := FactStatus.all [f.isPortuguese, f.bornInMacao, f.macaoIsPermanentHome]
      let item4 := FactStatus.all [f.isPortuguese, sevenYears, f.macaoIsPermanentHome]
      let item5 := FactStatus.all [
        FactStatus.not f.isChineseCitizen,
        FactStatus.not f.isPortuguese,
        sevenYears,
        f.macaoIsPermanentHome
      ]
      let item6 := FactStatus.all [f.parentIsItem5Pr, f.bornInMacao, under18]
      anyStatus [item1, item2, item3, item4, item5, item6])
    (conclusion := "满足第24条第2款第（一）至（六）项任一完整法定条件的个人，为澳门特别行政区永久性居民，享有居留权；其中第（二）（四）（五）项要求连续通常居住满7年（含7年），第（六）项要求年龄严格小于18周岁且父母属第（五）项永久性居民。")
    (scopeNote := "仅忠实按基本法第24条第2款原文判定；澳门第8/1999号法律等本地细化规定不自动并入本函数。")

/-- 第 24 条第（五）项 7 年精确边界与第（六）项 18 周岁精确边界。 -/
theorem art24_seven_year_and_eighteen_age_boundaries :
    (art24IsPermanentResident.expected
      ⟨.negated, .negated, .negated, .negated, .negated, some 7, .established, .negated, some 25⟩ = .established) ∧
    (art24IsPermanentResident.expected
      ⟨.negated, .negated, .negated, .negated, .negated, some 6, .established, .negated, some 25⟩ = .negated) ∧
    (art24IsPermanentResident.expected
      ⟨.negated, .negated, .established, .negated, .negated, some 0, .negated, .established, some 17⟩ = .established) ∧
    (art24IsPermanentResident.expected
      ⟨.negated, .negated, .established, .negated, .negated, some 0, .negated, .established, some 18⟩ = .negated) := by
  decide

/-- 待法学复核的文本范围不对称边界定理及本人第（五）项 7 年对照：
一名在澳门出生、年满 10 周岁（未满 18 周岁）、非中国籍且非葡籍、以澳门为永久居住地的未成年人，
若其父母并非第（五）项永久性居民（例如属第（一）至（四）项），则单凭亲子派生路径第（六）项无法适用：
连续通常居住 3 年时按基本法第 24 条第 2 款六项整体返回 `.negated`，但若本人连续通常居住满 7 年则可独立凭第（五）项返回 `.established`
（澳门本地细则另见澳门第 8/1999 号法律第 1 条第 1 款第 9 项）。 -/
theorem art24_item6_limited_to_item5_parents_boundary :
    art24IsPermanentResident.expected
      ⟨.negated, .negated, .established, .negated, .negated, some 3, .established, .negated, some 10⟩ = .negated ∧
    art24IsPermanentResident.expected
      ⟨.negated, .negated, .established, .negated, .negated, some 7, .established, .negated, some 10⟩ = .established := by
  decide

/-- 第 24 条第 2 款全部六项永久性居民资格全称刻画（锁定第（一）至（六）项、7 年门槛、18 周岁门槛及 `none` 未决传播）。 -/
theorem art24_permanent_resident_universal (f : Art24PermanentResidentFacts) :
    let sevenYears : FactStatus :=
      match f.continuousOrdinaryYears with | some y => FactStatus.ofBool (decide (7 ≤ y)) | none => .undetermined
    let under18 : FactStatus :=
      match f.ageYears with | some a => FactStatus.ofBool (decide (a < 18)) | none => .undetermined
    let item1 := FactStatus.and f.isChineseCitizen (FactStatus.or f.bornInMacao f.bornOutsideMacaoToItem1Parent)
    let item2 := FactStatus.and f.isChineseCitizen (FactStatus.or sevenYears f.bornOutsideMacaoToItem2ParentAfterPr)
    let item3 := FactStatus.all [f.isPortuguese, f.bornInMacao, f.macaoIsPermanentHome]
    let item4 := FactStatus.all [f.isPortuguese, sevenYears, f.macaoIsPermanentHome]
    let item5 := FactStatus.all [FactStatus.not f.isChineseCitizen, FactStatus.not f.isPortuguese, sevenYears, f.macaoIsPermanentHome]
    let item6 := FactStatus.all [f.parentIsItem5Pr, f.bornInMacao, under18]
    (art24IsPermanentResident.expected f = .established ↔
      item1 = .established ∨ item2 = .established ∨ item3 = .established ∨
      item4 = .established ∨ item5 = .established ∨ item6 = .established) ∧
    (art24IsPermanentResident.expected f = .negated ↔
      item1 = .negated ∧ item2 = .negated ∧ item3 = .negated ∧
      item4 = .negated ∧ item5 = .negated ∧ item6 = .negated) ∧
    (art24IsPermanentResident.expected ⟨.established, .negated, .negated, .negated, .negated, none, .negated, .negated, some 30⟩ = .undetermined) ∧
    (art24IsPermanentResident.expected ⟨.negated, .negated, .established, .negated, .negated, some 0, .negated, .established, none⟩ = .undetermined) := by
  refine ⟨?_, ?_, rfl, rfl⟩
  · simp only [art24IsPermanentResident, LegalModel.withExpected, anyStatus_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
  · simp only [art24IsPermanentResident, LegalModel.withExpected, anyStatus_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]

/-! ## 第 25 条：法律面前一律平等与十项禁止歧视事由 -/

/-- 第 25 条明列的十项不得据以歧视的事由。 -/
@[legal_model, legal_non_action] inductive Art25ProtectedGround where
  | nationality          -- 国籍
  | descent              -- 血统
  | race                 -- 种族
  | sex                  -- 性别
  | language             -- 语言
  | religion             -- 宗教
  | politicalOrThought   -- 政治或思想信仰
  | educationLevel       -- 文化程度
  | economicStatus       -- 经济状况
  | socialCondition      -- 社会条件
  deriving DecidableEq, Repr

@[legal_model] def art25ProtectedGrounds : LegalModel (List Art25ProtectedGround) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 25) "1" "澳门居民在法律面前一律平等，不因国籍、血统、种族、性别、语言、宗教、政治或思想信仰、文化程度、经济状况或社会条件而受到歧视。")
    "第25条确立澳门居民法律面前一律平等原则，并明列十项禁止歧视事由。"
    "基于本法其他条款明示的国籍或永久性居民资格区分（如第26、46、63条）属基本法内部特别规定。"
    [.nationality, .descent, .race, .sex, .language,
     .religion, .politicalOrThought, .educationLevel, .economicStatus, .socialCondition]

@[legal_model] def art25ProtectedGroundsMap : LegalModel.EnumerationMapping art25ProtectedGrounds :=
  art25ProtectedGrounds.mapAtoms [
    ("国籍", .nationality),
    ("血统", .descent),
    ("种族", .race),
    ("性别", .sex),
    ("语言", .language),
    ("宗教", .religion),
    ("政治或思想信仰", .politicalOrThought),
    ("文化程度", .educationLevel),
    ("经济状况", .economicStatus),
    ("社会条件", .socialCondition)
  ]

/-- 第 25 条平等权合规核定事实。 -/
@[legal_model] structure Art25EqualityFacts where
  isMacaoResident : FactStatus
  ground : Art25ProtectedGround
  discriminatedBasedOnGround : FactStatus
  deriving DecidableEq, Repr

/-- 第 25 条：对澳门居民基于十项受保护事由任一项实施歧视即违反平等原则。 -/
@[legal_model] def art25EqualityCompliant : LegalModel (Art25EqualityFacts → FactStatus) :=
  art25ProtectedGrounds.withExpected
    (fun f =>
      if art25ProtectedGrounds.expected.contains f.ground then
        whenStatus f.isMacaoResident (FactStatus.not f.discriminatedBasedOnGround) .undetermined
      else .negated)
    (conclusion := "澳门居民不得因十项受保护事由任一项而受到歧视。")

theorem art25_discrimination_on_any_ground_violates (f : Art25EqualityFacts) :
    art25EqualityCompliant.expected f =
      whenStatus f.isMacaoResident (FactStatus.not f.discriminatedBasedOnGround) .undetermined ∧
    art25EqualityCompliant.expected ⟨.established, f.ground, .established⟩ = .negated ∧
    art25EqualityCompliant.expected ⟨.established, f.ground, .negated⟩ = .established ∧
    art25EqualityCompliant.expected ⟨.established, f.ground, .undetermined⟩ = .undetermined := by
  cases f with
  | mk r g d =>
    cases r <;> cases g <;> cases d <;> decide

/-! ## 第 26 条：永久性居民的选举权和被选举权 -/

/-- 第 26 条选举权和被选举权资格核定事实。 -/
@[legal_model] structure Art26ElectoralRightsFacts where
  isPermanentResident : FactStatus
  meetsStatutoryElectoralConditions : FactStatus
  deriving DecidableEq, Repr

/-- 第 26 条：澳门特区永久性居民依法享有选举权和被选举权。 -/
@[legal_model] def art26ElectoralRights : LegalModel (Art26ElectoralRightsFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 26) "1" "澳门特别行政区永久性居民依法享有选举权和被选举权。")
    "享有选举权和被选举权以具备澳门特别行政区永久性居民身份且符合法定条件为前提；非永久性居民不适用本条。"
    "具体选民登记与参选资格另由澳门选举法律规定。"
    (fun f => FactStatus.and f.isPermanentResident f.meetsStatutoryElectoralConditions)

theorem art26_requires_permanent_resident (f : Art26ElectoralRightsFacts) :
    art26ElectoralRights.expected f =
      FactStatus.and f.isPermanentResident f.meetsStatutoryElectoralConditions ∧
    art26ElectoralRights.expected ⟨.negated, f.meetsStatutoryElectoralConditions⟩ = .negated ∧
    art26ElectoralRights.expected ⟨.established, f.meetsStatutoryElectoralConditions⟩ =
      f.meetsStatutoryElectoralConditions ∧
    art26ElectoralRights.expected ⟨.undetermined, .established⟩ = .undetermined := by
  cases f with
  | mk pr s =>
    cases pr <;> cases s <;> decide

/-! ## 第 27 条：言论、新闻、出版、结社、集会、游行、示威、工会与罢工九项自由 -/

/-- 第 27 条明列的九项政治与劳工表达自由。 -/
@[legal_model, legal_non_action] inductive Art27Freedom where
  | speech        -- 言论
  | press         -- 新闻
  | publication   -- 出版
  | association   -- 结社
  | assembly      -- 集会
  | procession    -- 游行
  | demonstration -- 示威
  | tradeUnion    -- 组织和参加工会
  | strike        -- 罢工
  deriving DecidableEq, Repr

@[legal_model] def art27Freedoms : LegalModel (List Art27Freedom) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 27) "1" "澳门居民享有言论、新闻、出版的自由，结社、集会、游行、示威的自由，组织和参加工会、罢工的权利和自由。")
    "第27条明列澳门居民享有的九项表达、集会结社及劳工组织罢工权利与自由。"
    "对上述权利自由的任何限制均须通过第40条第2款双重审查。"
    [.speech, .press, .publication, .association, .assembly,
     .procession, .demonstration, .tradeUnion, .strike]

@[legal_model] def art27FreedomsMap : LegalModel.EnumerationMapping art27Freedoms :=
  art27Freedoms.mapAtoms [
    ("言论", .speech),
    ("新闻", .press),
    ("出版", .publication),
    ("结社", .association),
    ("集会", .assembly),
    ("游行", .procession),
    ("示威", .demonstration),
    ("组织和参加工会", .tradeUnion),
    ("罢工", .strike)
  ]

/-- 第 27 条权利享有核定。 -/
@[legal_model] def art27HasFreedom : LegalModel (FactStatus → Art27Freedom → FactStatus) :=
  art27Freedoms.withExpected
    (fun isResident fr => if art27Freedoms.expected.contains fr then isResident else .negated)
    (conclusion := "凡经核定为澳门居民者，依法享有第27条全部九项自由。")

theorem art27_resident_enjoys_all_nine_freedoms (r : FactStatus) (fr : Art27Freedom) :
    art27HasFreedom.expected r fr = r := by
  cases fr <;> rfl

/-! ## 第 28 条：人身自由、人身保护令与禁止酷刑 -/

/-- 第 28 条人身自由保障核定事实。
字段契约按第 28 条第 2 款原文严格区分：第 1 句并列禁止“逮捕、拘留、监禁”，
第 2 句人身保护令救济仅列明针对“任意或非法的拘留、监禁”（`arbitraryOrUnlawfulDetentionOrImprisonment`），
单有任意或非法逮捕而未发生拘留、监禁（`arbitraryOrUnlawfulArrest`）归入人身自由侵害而不自动触发第 2 句人身保护令。 -/
@[legal_model] structure Art28PersonalLibertyFacts where
  isMacaoResident : FactStatus
  arbitraryOrUnlawfulArrest : FactStatus
  arbitraryOrUnlawfulDetentionOrImprisonment : FactStatus
  unlawfulBodySearchOrRestriction : FactStatus
  tortureOrInhumanTreatment : FactStatus
  deriving DecidableEq, Repr

/-- 第 28 条评估结果：人身自由是否受侵害，以及居民是否享有向法院申请人身保护令的救济权。 -/
@[legal_model] structure Art28LibertyOutcome where
  personalLibertyCompliant : FactStatus
  entitledToHabeasCorpus : FactStatus
  deriving DecidableEq, Repr

/-- 第 28 条：禁止任意或非法逮捕拘留监禁、非法搜查身体及酷刑/非人道对待；遭任意或非法拘留监禁时有权向法院申请人身保护令。 -/
@[legal_model] def art28PersonalLiberty :
    LegalModel (Art28PersonalLibertyFacts → Art28LibertyOutcome) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 28) "2" "澳门居民不受任意或非法的逮捕、拘留、监禁。对任意或非法的拘留、监禁，居民有权向法院申请颁发人身保护令。")
    "任意或非法逮捕、拘留、监禁，非法搜身或限制人身自由，以及酷刑或非人道对待任一成立，即违反第28条；对任意或非法的拘留、监禁，居民有权向法院申请颁发人身保护令。"
    "第28条第2款前句列逮捕、拘留、监禁三项，后句人身保护令仅明文列拘留、监禁两项，模型以两独立字段分别刻画，不把单纯逮捕混同为拘留监禁。"
    (fun f =>
      let anyViolation := anyStatus [
        f.arbitraryOrUnlawfulArrest,
        f.arbitraryOrUnlawfulDetentionOrImprisonment,
        f.unlawfulBodySearchOrRestriction,
        f.tortureOrInhumanTreatment
      ]
      { personalLibertyCompliant := whenStatus f.isMacaoResident (FactStatus.not anyViolation) .undetermined
        entitledToHabeasCorpus := FactStatus.and f.isMacaoResident f.arbitraryOrUnlawfulDetentionOrImprisonment })
    (methods := [.literal, .systematic])
    (supporting := [
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 28) "1" "澳门居民的人身自由不受侵犯。") "第28条第1款确立人身自由不受侵犯原则。",
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 28) "3" "禁止非法搜查居民的身体、剥夺或者限制居民的人身自由。") "第28条第3款禁止非法搜身及限制自由。",
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 28) "4" "禁止对居民施行酷刑或予以非人道的对待。") "第28条第4款绝对禁止酷刑和非人道对待。"
    ])

theorem art28_unlawful_restraint_triggers_habeas_corpus_and_violates (a s t : FactStatus) :
    (art28PersonalLiberty.expected ⟨.established, a, .established, s, t⟩).personalLibertyCompliant = .negated ∧
    (art28PersonalLiberty.expected ⟨.established, a, .established, s, t⟩).entitledToHabeasCorpus = .established ∧
    (art28PersonalLiberty.expected ⟨.established, .established, .negated, .negated, .negated⟩).personalLibertyCompliant = .negated ∧
    (art28PersonalLiberty.expected ⟨.established, .established, .negated, .negated, .negated⟩).entitledToHabeasCorpus = .negated := by
  cases a <;> cases s <;> cases t <;> decide

/-- 第 28 条双输出全称刻画与三态未决传播定理（锁定人身自由合规与人身保护令双组件及居民身份未决保持）。 -/
theorem art28_full_outcome_universal (f : Art28PersonalLibertyFacts) :
    let out := art28PersonalLiberty.expected f
    let anyV := anyStatus [f.arbitraryOrUnlawfulArrest, f.arbitraryOrUnlawfulDetentionOrImprisonment,
      f.unlawfulBodySearchOrRestriction, f.tortureOrInhumanTreatment]
    out.personalLibertyCompliant = whenStatus f.isMacaoResident (FactStatus.not anyV) .undetermined ∧
    out.entitledToHabeasCorpus = FactStatus.and f.isMacaoResident f.arbitraryOrUnlawfulDetentionOrImprisonment ∧
    (art28PersonalLiberty.expected
      ⟨.undetermined, f.arbitraryOrUnlawfulArrest, .established, f.unlawfulBodySearchOrRestriction, f.tortureOrInhumanTreatment⟩) =
      ⟨.undetermined, .undetermined⟩ := by
  refine ⟨rfl, rfl, rfl⟩

/-! ## 第 29 条：罪刑法定、尽早受审与无罪推定 -/

/-- 第 29 条刑事法治保障核定事实。 -/
@[legal_model] structure Art29CriminalGuaranteeFacts where
  expresslyCriminalByLawAtActTime : FactStatus
  punishableByLawAtActTime : FactStatus
  convictedByCourt : FactStatus
  deriving DecidableEq, Repr

/-- 第 29 条评估结果：是否允许科处刑罚，以及是否仍须假定无罪。 -/
@[legal_model] structure Art29Outcome where
  penaltyPermissible : FactStatus
  presumedInnocent : FactStatus
  deriving DecidableEq, Repr

/-- 第 29 条：除行为依照当时法律明文规定为犯罪和应受惩处外不受刑罚处罚；在法院判罪前均假定无罪。 -/
@[legal_model] def art29CriminalGuarantees :
    LegalModel (Art29CriminalGuaranteeFacts → Art29Outcome) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 29) "1" "澳门居民除其行为依照当时法律明文规定为犯罪和应受惩处外，不受刑罚处罚。")
    "科处刑罚须同时满足行为时法律明文规定为犯罪且应受惩处；在法院判罪之前一律假定无罪。"
    "第29条第2款同时赋予被指控犯罪者尽早接受法院审判的权利。"
    (fun f =>
      { penaltyPermissible := FactStatus.and f.expresslyCriminalByLawAtActTime f.punishableByLawAtActTime
        presumedInnocent := FactStatus.not f.convictedByCourt })
    (methods := [.literal, .systematic])
    (supporting := [
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 29) "2" "澳门居民在被指控犯罪时，享有尽早接受法院审判的权利，在法院判罪之前均假定无罪。")
        "第29条第2款确立尽早受审权与无罪推定。"
    ])

theorem art29_no_retroactive_punishment_and_presumption_of_innocence (c p : FactStatus) :
    (art29CriminalGuarantees.expected ⟨.negated, p, .negated⟩).penaltyPermissible = .negated ∧
    (art29CriminalGuarantees.expected ⟨c, p, .negated⟩).presumedInnocent = .established := by
  cases c <;> cases p <;> decide

/-- 第 29 条双输出全称刻画与三态未决传播定理（锁定刑罚许可与无罪推定双组件）。 -/
theorem art29_full_outcome_universal (f : Art29CriminalGuaranteeFacts) :
    let out := art29CriminalGuarantees.expected f
    out.penaltyPermissible = FactStatus.and f.expresslyCriminalByLawAtActTime f.punishableByLawAtActTime ∧
    out.presumedInnocent = FactStatus.not f.convictedByCourt ∧
    (art29CriminalGuarantees.expected ⟨.established, .undetermined, .undetermined⟩) = ⟨.undetermined, .undetermined⟩ := by
  refine ⟨rfl, rfl, rfl⟩

/-! ## 第 30 条：人格尊严、名誉权与隐私权 -/

/-- 第 30 条人格尊严与隐私权保障核定事实。 -/
@[legal_model] structure Art30DignityFacts where
  insultLibelOrFalseAccusation : FactStatus
  infringesReputationOrPrivacy : FactStatus
  deriving DecidableEq, Repr

/-- 第 30 条：禁止以任何方法侮辱、诽谤和诬告陷害，保护名誉权及私人生活和家庭生活隐私权。 -/
@[legal_model] def art30DignityAndPrivacy : LegalModel (Art30DignityFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 30) "1" "澳门居民的人格尊严不受侵犯。禁止用任何方法对居民进行侮辱、诽谤和诬告陷害。")
    "凡存在侮辱、诽谤、诬告陷害或侵犯个人名誉权、私人生活和家庭生活隐私权情形，即不符合第30条。"
    "两款合并作为人格尊严与名誉隐私底线核对。"
    (fun f => FactStatus.not (FactStatus.or f.insultLibelOrFalseAccusation f.infringesReputationOrPrivacy))
    (methods := [.literal, .systematic])
    (supporting := [
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 30) "2" "澳门居民享有个人的名誉权、私人生活和家庭生活的隐私权。")
        "第30条第2款明定名誉权与私人/家庭生活隐私权。"
    ])

theorem art30_insult_or_privacy_infringement_violates (f : Art30DignityFacts) :
    art30DignityAndPrivacy.expected f =
      FactStatus.not (FactStatus.or f.insultLibelOrFalseAccusation f.infringesReputationOrPrivacy) ∧
    art30DignityAndPrivacy.expected ⟨.established, f.infringesReputationOrPrivacy⟩ = .negated ∧
    art30DignityAndPrivacy.expected ⟨f.insultLibelOrFalseAccusation, .established⟩ = .negated ∧
    art30DignityAndPrivacy.expected ⟨.negated, .negated⟩ = .established := by
  cases f with
  | mk a b =>
    cases a <;> cases b <;> decide

/-! ## 第 31 条：住宅和其他房屋不受侵犯 -/

/-- 第 31 条住宅不受侵犯核定事实。 -/
@[legal_model] structure Art31HomeFacts where
  isSearchOrIntrusionOfHomeOrPremises : FactStatus
  isArbitraryOrUnlawful : FactStatus
  deriving DecidableEq, Repr

/-- 第 31 条：禁止任意或非法搜查、侵入居民的住宅和其他房屋。 -/
@[legal_model] def art31HomeInviolability : LegalModel (Art31HomeFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 31) "1" "澳门居民的住宅和其他房屋不受侵犯。禁止任意或非法搜查、侵入居民的住宅和其他房屋。")
    "对居民住宅和其他房屋实施搜查或侵入且属任意或非法的，构成违宪侵权；合法依法搜查不属本条禁止。"
    "具体搜查令状及法定程序由澳门刑事诉讼法等法律规定。"
    (fun f => FactStatus.not (FactStatus.and f.isSearchOrIntrusionOfHomeOrPremises f.isArbitraryOrUnlawful))

theorem art31_arbitrary_home_search_prohibited (f : Art31HomeFacts) :
    (art31HomeInviolability.expected f = .established ↔
      f.isSearchOrIntrusionOfHomeOrPremises = .negated ∨ f.isArbitraryOrUnlawful = .negated) ∧
    (art31HomeInviolability.expected f = .negated ↔
      f.isSearchOrIntrusionOfHomeOrPremises = .established ∧ f.isArbitraryOrUnlawful = .established) ∧
    art31HomeInviolability.expected ⟨.established, .established⟩ = .negated ∧
    art31HomeInviolability.expected ⟨.established, .negated⟩ = .established := by
  cases f with
  | mk s a => cases s <;> cases a <;> decide

/-! ## 第 32 条：通讯自由和通讯秘密及法定检查例外 -/

/-- 第 32 条通讯检查合法性核定事实。 -/
@[legal_model] structure Art32CommunicationInspectionFacts where
  forPublicSecurity : FactStatus
  forCriminalInvestigation : FactStatus
  byCompetentAuthority : FactStatus
  inAccordanceWithLaw : FactStatus
  deriving DecidableEq, Repr

/-- 第 32 条：通讯检查仅在满足“公共安全或追查刑事犯罪需要 + 有关机关 + 依照法律规定”三重条件时方为合法，
否则任何部门或个人不得以任何理由侵犯。 -/
@[legal_model] def art32InspectionPermitted :
    LegalModel (Art32CommunicationInspectionFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 32) "1" "澳门居民的通讯自由和通讯秘密受法律保护。除因公共安全和追查刑事犯罪的需要，由有关机关依照法律规定对通讯进行检查外，任何部门或个人不得以任何理由侵犯居民的通讯自由和通讯秘密。")
    "第32条对通讯检查设定严格三要件：法定目的（公共安全或追查刑事犯罪）∧ 适格机关 ∧ 依法定程序，缺一不可。"
    "不满足全部三要件的检查均属侵犯通讯自由和通讯秘密。"
    (fun f => FactStatus.all [
      FactStatus.or f.forPublicSecurity f.forCriminalInvestigation,
      f.byCompetentAuthority,
      f.inAccordanceWithLaw
    ])

theorem art32_inspection_requires_purpose_authority_and_law (f : Art32CommunicationInspectionFacts) :
    (art32InspectionPermitted.expected f = .established ↔
      (f.forPublicSecurity = .established ∨ f.forCriminalInvestigation = .established) ∧
      f.byCompetentAuthority = .established ∧
      f.inAccordanceWithLaw = .established) ∧
    (art32InspectionPermitted.expected f = .negated ↔
      (f.forPublicSecurity = .negated ∧ f.forCriminalInvestigation = .negated) ∨
      f.byCompetentAuthority = .negated ∨
      f.inAccordanceWithLaw = .negated) := by
  cases f with
  | mk ps ci ca law =>
    cases ps <;> cases ci <;> cases ca <;> cases law <;> decide

/-! ## 第 33 条：迁徙、移居与出入境自由及出境免特批规则 -/

/-- 第 33 条持有效旅行证件出境自由核定事实。 -/
@[legal_model] structure Art33DepartureFacts where
  holdsValidTravelDocument : FactStatus
  restrainedByLaw : FactStatus
  deriving DecidableEq, Repr

/-- 第 33 条：有效旅行证件持有人除非受到法律制止，可自由离开澳门特区，无需特别批准。 -/
@[legal_model] def art33FreeDepartureWithoutSpecialApproval :
    LegalModel (Art33DepartureFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 33) "1" "澳门居民有在澳门特别行政区境内迁徙的自由，有移居其他国家和地区的自由。澳门居民有旅行和出入境的自由，有依照法律取得各种旅行证件的权利。有效旅行证件持有人，除非受到法律制止，可自由离开澳门特别行政区，无需特别批准。")
    "持有有效旅行证件且未受法律制止者，可自由离开澳门特区，不得附加特别批准要求。"
    "本条亦保障境内迁徙、移居海外、旅行出入境自由及依法取得旅行证件权。"
    (fun f => unlessException f.holdsValidTravelDocument f.restrainedByLaw)

theorem art33_valid_doc_unrestrained_leaves_freely (v r : FactStatus) :
    (art33FreeDepartureWithoutSpecialApproval.expected ⟨v, r⟩ = .established ↔
      v = .established ∧ r = .negated) ∧
    (art33FreeDepartureWithoutSpecialApproval.expected ⟨v, r⟩ = .negated ↔
      v = .negated ∨ r = .established) := by
  exact ⟨unlessException_eq_established_iff v r, unlessException_eq_negated_iff v r⟩

/-! ## 第 34 条：信仰自由与宗教信仰自由 -/

/-- 第 34 条明列的信仰及宗教活动自由维度。 -/
@[legal_model, legal_non_action] inductive Art34BeliefActivity where
  | conscience          -- 信仰的自由
  | religiousBelief     -- 宗教信仰的自由
  | publicPreaching     -- 公开传教
  | religiousActivities -- 举行、参加宗教活动
  deriving DecidableEq, Repr

@[legal_model] def art34BeliefActivities : LegalModel (List Art34BeliefActivity) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 34) "2" "澳门居民有宗教信仰的自由，有公开传教和举行、参加宗教活动的自由。")
    "第34条同时保障一般信仰自由、宗教信仰自由、公开传教自由及举行和参加宗教活动的自由。"
    "宗教组织不干预原则与办学慈善权利另见第128条。"
    [.conscience, .religiousBelief, .publicPreaching, .religiousActivities]
    (methods := [.literal, .systematic])
    (supporting := [
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 34) "1" "澳门居民有信仰的自由。") "第34条第1款确立一般信仰自由。"
    ])

@[legal_model] def art34BeliefActivitiesMap : LegalModel.EnumerationMapping art34BeliefActivities :=
  art34BeliefActivities.mapAtoms [
    ("信仰的自由", .conscience),
    ("宗教信仰的自由", .religiousBelief),
    ("公开传教", .publicPreaching),
    ("举行、参加宗教活动", .religiousActivities)
  ]

@[legal_model] def art34FreedomProtected :
    LegalModel (FactStatus → Art34BeliefActivity → FactStatus) :=
  art34BeliefActivities.withExpected
    (fun isResident act => if art34BeliefActivities.expected.contains act then isResident else .negated)
    (conclusion := "澳门居民享有全部四类信仰与宗教活动自由。")

theorem art34_protects_all_four_belief_activities (r : FactStatus) (a : Art34BeliefActivity) :
    art34FreedomProtected.expected r a = r := by
  cases a <;> rfl

/-! ## 第 35 条：选择职业和工作的自由 -/

/-- 第 35 条职业选择自由核定事实。 -/
@[legal_model] structure Art35OccupationFacts where
  isMacaoResident : FactStatus
  unlawfulCoercionOrArbitraryBar : FactStatus
  deriving DecidableEq, Repr

/-- 第 35 条：澳门居民有选择职业和工作的自由。 -/
@[legal_model] def art35OccupationFreedom : LegalModel (Art35OccupationFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 35) "1" "澳门居民有选择职业和工作的自由。")
    "澳门居民依法享有选择职业和工作的自由，不受非法强制或任意剥夺。"
    "依法设定的专业执业资格门槛见第129条及第40条第2款。"
    (fun f => unlessException f.isMacaoResident f.unlawfulCoercionOrArbitraryBar)

theorem art35_occupation_freedom_iff (r c : FactStatus) :
    (art35OccupationFreedom.expected ⟨r, c⟩ = .established ↔
      r = .established ∧ c = .negated) ∧
    (art35OccupationFreedom.expected ⟨r, c⟩ = .negated ↔
      r = .negated ∨ c = .established) := by
  exact ⟨unlessException_eq_established_iff r c, unlessException_eq_negated_iff r c⟩

/-! ## 第 36 条：诉诸法院、律师协助、司法补救与行政诉讼权 -/

/-- 第 36 条明列的司法救济与行政诉讼权项。 -/
@[legal_model, legal_non_action] inductive Art36JudicialRemedyRight where
  | accessToLawAndCourts  -- 诉诸法律，向法院提起诉讼
  | legalCounsel          -- 得到律师的帮助
  | judicialRemedy        -- 获得司法补救
  | sueExecutiveOrgan     -- 对行政部门和行政人员的行为向法院提起诉讼
  deriving DecidableEq, Repr

@[legal_model] def art36JudicialRemedyRights : LegalModel (List Art36JudicialRemedyRight) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 36) "1" "澳门居民有权诉诸法律，向法院提起诉讼，得到律师的帮助以保护自己的合法权益，以及获得司法补救。")
    "第36条保障居民诉诸法院、获得律师帮助、获得司法补救以及就行政部门和行政人员行为提起行政诉讼的四项司法权能。"
    "行政诉讼的审级管辖另见第86条（行政法院及中级法院上诉）。"
    [.accessToLawAndCourts, .legalCounsel, .judicialRemedy, .sueExecutiveOrgan]
    (methods := [.literal, .systematic])
    (supporting := [
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 36) "2" "澳门居民有权对行政部门和行政人员的行为向法院提起诉讼。")
        "第36条第2款专设对行政部门和行政人员行为的司法起诉权。"
    ])

@[legal_model] def art36JudicialRemedyRightsMap :
    LegalModel.EnumerationMapping art36JudicialRemedyRights :=
  art36JudicialRemedyRights.mapAtoms [
    ("诉诸法律，向法院提起诉讼", .accessToLawAndCourts),
    ("得到律师的帮助", .legalCounsel),
    ("获得司法补救", .judicialRemedy),
    ("对行政部门和行政人员的行为向法院提起诉讼", .sueExecutiveOrgan)
  ]

@[legal_model] def art36RightAvailable :
    LegalModel (FactStatus → Art36JudicialRemedyRight → FactStatus) :=
  art36JudicialRemedyRights.withExpected
    (fun isResident right =>
      if art36JudicialRemedyRights.expected.contains right then isResident else .negated)
    (conclusion := "澳门居民享有第36条全部四项司法救济及行政诉讼权利。")

theorem art36_administrative_litigation_right_guaranteed (r : FactStatus) (right : Art36JudicialRemedyRight) :
    art36RightAvailable.expected r right = r := by
  cases right <;> rfl

/-! ## 第 37 条：教育、学术研究、文学艺术创作和其他文化活动自由 -/

/-- 第 37 条明列的四类文化与学术自由活动。 -/
@[legal_model, legal_non_action] inductive Art37CulturalActivity where
  | education             -- 教育
  | academicResearch      -- 学术研究
  | literaryArtCreation   -- 文学艺术创作
  | otherCulturalActivity -- 其他文化活动
  deriving DecidableEq, Repr

@[legal_model] def art37CulturalActivities : LegalModel (List Art37CulturalActivity) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 37) "1" "澳门居民有从事教育、学术研究、文学艺术创作和其他文化活动的自由。")
    "第37条明列澳门居民从事教育、学术研究、文学艺术创作和其他文化活动四项自由。"
    "学校办学自主性及作者权益保护另见第六章第122、125条。"
    [.education, .academicResearch, .literaryArtCreation, .otherCulturalActivity]

@[legal_model] def art37CulturalActivitiesMap :
    LegalModel.EnumerationMapping art37CulturalActivities :=
  art37CulturalActivities.mapAtoms [
    ("教育", .education),
    ("学术研究", .academicResearch),
    ("文学艺术创作", .literaryArtCreation),
    ("其他文化活动", .otherCulturalActivity)
  ]

@[legal_model] def art37CulturalFreedom :
    LegalModel (FactStatus → Art37CulturalActivity → FactStatus) :=
  art37CulturalActivities.withExpected
    (fun isResident act =>
      if art37CulturalActivities.expected.contains act then isResident else .negated)
    (conclusion := "澳门居民依法享有从事教育、学术研究、文学艺术创作和其他文化活动的自由。")

theorem art37_all_cultural_activities_protected (r : FactStatus) (a : Art37CulturalActivity) :
    art37CulturalFreedom.expected r a = r := by
  cases a <;> rfl

/-! ## 第 38 条：婚姻家庭、自愿生育与特定群体保护 -/

/-- 第 38 条受保护群体与家庭权利类别。 -/
@[legal_model, legal_non_action] inductive Art38ProtectedSubject where
  | marriageFamilyVoluntaryBirth -- 婚姻自由、成立家庭和自愿生育的权利
  | women                        -- 妇女
  | minors                       -- 未成年人
  | elderly                      -- 老年人
  | personsWithDisabilities      -- 残疾人
  deriving DecidableEq, Repr

@[legal_model] def art38ProtectedSubjects : LegalModel (List Art38ProtectedSubject) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 38) "1" "澳门居民的婚姻自由、成立家庭和自愿生育的权利受法律保护。")
    "第38条涵盖婚姻家庭与自愿生育权，以及妇女、未成年人、老年人和残疾人的特别保护与关怀。"
    "三款分别规定一般家庭生育权利、妇女合法权益保护以及未成年人/老年人/残疾人关怀保护。"
    [.marriageFamilyVoluntaryBirth, .women, .minors, .elderly, .personsWithDisabilities]
    (methods := [.literal, .systematic])
    (supporting := [
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 38) "2" "妇女的合法权益受澳门特别行政区的保护。") "第38条第2款保障妇女合法权益。",
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 38) "3" "未成年人、老年人和残疾人受澳门特别行政区的关怀和保护。") "第38条第3款关怀保护弱势群体。"
    ])

@[legal_model] def art38ProtectedSubjectsMap :
    LegalModel.EnumerationMapping art38ProtectedSubjects :=
  art38ProtectedSubjects.mapAtoms [
    ("婚姻自由、成立家庭和自愿生育的权利", .marriageFamilyVoluntaryBirth),
    ("妇女", .women),
    ("未成年人", .minors),
    ("老年人", .elderly),
    ("残疾人", .personsWithDisabilities)
  ]

@[legal_model] def art38ProtectionApplies :
    LegalModel (Art38ProtectedSubject → FactStatus → FactStatus) :=
  art38ProtectedSubjects.withExpected
    (fun s belongs => if art38ProtectedSubjects.expected.contains s then belongs else .negated)
    (conclusion := "凡属第38条所列家庭权利或特定群体范围者，依法受澳门特别行政区保护或关怀。")

theorem art38_all_five_categories_protected (s : Art38ProtectedSubject) (b : FactStatus) :
    art38ProtectionApplies.expected s b = b := by
  cases s <;> rfl

/-! ## 第 39 条：社会福利、劳工福利待遇与退休保障 -/

/-- 第 39 条社会福利与劳工保障核定事实。 -/
@[legal_model] structure Art39WelfareFacts where
  isMacaoResident : FactStatus
  meetsStatutoryWelfareCriteria : FactStatus
  isWorkerWithWelfareOrRetirementRight : FactStatus
  deriving DecidableEq, Repr

/-- 第 39 条：居民依法享受社会福利；劳工的福利待遇和退休保障受法律保护。 -/
@[legal_model] def art39SocialWelfareAndLaborSecurity :
    LegalModel (Art39WelfareFacts → FactStatus × FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 39) "1" "澳门居民有依法享受社会福利的权利。劳工的福利待遇和退休保障受法律保护。")
    "区分一般居民依法享受社会福利权与劳工福利待遇及退休保障受法律保护两项独立保障。"
    "社会福利发展改进政策另见第130条，劳工政策另见第115条。"
    (fun f =>
      (FactStatus.and f.isMacaoResident f.meetsStatutoryWelfareCriteria,
       f.isWorkerWithWelfareOrRetirementRight))

theorem art39_welfare_and_retirement_distinct (r c w : FactStatus) :
    ((art39SocialWelfareAndLaborSecurity.expected ⟨r, c, w⟩).1 = .established ↔
      r = .established ∧ c = .established) ∧
    ((art39SocialWelfareAndLaborSecurity.expected ⟨r, c, w⟩).1 = .negated ↔
      r = .negated ∨ c = .negated) ∧
    (art39SocialWelfareAndLaborSecurity.expected ⟨r, c, w⟩).2 = w ∧
    (art39SocialWelfareAndLaborSecurity.expected ⟨.undetermined, .established, .undetermined⟩ =
      (.undetermined, .undetermined)) := by
  refine ⟨?_, ?_, rfl, rfl⟩
  · simpa [art39SocialWelfareAndLaborSecurity, LegalModel.literal] using
      FactStatus.and_eq_established_iff r c
  · simpa [art39SocialWelfareAndLaborSecurity, LegalModel.literal] using
      and_eq_negated_iff r c

/-! ## 第 40 条：国际公约继续有效与权利限制双重合法性门槛 -/

/-- 第 40 条第 1 款明列的三类国际公约。 -/
@[legal_model, legal_non_action] inductive Art40InternationalCovenant where
  | iccpr          -- 《公民权利和政治权利国际公约》
  | icescr         -- 《经济、社会与文化权利的国际公约》
  | iloConventions -- 国际劳工公约
  deriving DecidableEq, Repr

@[legal_model] def art40Covenants : LegalModel (List Art40InternationalCovenant) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 40) "1" "《公民权利和政治权利国际公约》、《经济、社会与文化权利的国际公约》和国际劳工公约适用于澳门的有关规定继续有效，通过澳门特别行政区的法律予以实施。")
    "第40条第1款确认《公民权利和政治权利国际公约》《经济、社会与文化权利的国际公约》和国际劳工公约适用于澳门的有关规定继续有效并通过澳门特区法律实施。"
    "公约规定需通过澳门特别行政区法律予以实施，而非直接越过本地立法。"
    [.iccpr, .icescr, .iloConventions]

@[legal_model] def art40CovenantsMap : LegalModel.EnumerationMapping art40Covenants :=
  art40Covenants.mapAtoms [
    ("《公民权利和政治权利国际公约》", .iccpr),
    ("《经济、社会与文化权利的国际公约》", .icescr),
    ("国际劳工公约", .iloConventions)
  ]

/-- 第 40 条第 2 款权利与自由限制措施合宪性审查事实。 -/
@[legal_model] structure Art40RestrictionFacts where
  prescribedByLaw : FactStatus
  contravenesArt40Para1Covenants : FactStatus
  deriving DecidableEq, Repr

/-- 第 40 条第 2 款：对澳门居民权利和自由的任何限制，必须同时满足（1）依法规定 且（2）不与第 40 条第 1 款适用国际公约规定抵触。 -/
@[legal_model] def art40RestrictionPermissible :
    LegalModel (Art40RestrictionFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 40) "2" "澳门居民享有的权利和自由，除依法规定外不得限制，此种限制不得与本条第一款规定抵触。")
    "限制澳门居民权利和自由必须通过“依法规定”与“不抵触第一款国际公约规定”双重约束，任一不满足即属违宪限制。"
    "本条款构成第三章全部基本权利限制审查的总闸门。"
    (fun f => unlessException f.prescribedByLaw f.contravenesArt40Para1Covenants)
    (methods := [.literal, .systematic])
    (supporting := [
      .related art40Covenants.reading.source "第40条第1款指明三大国际公约继续有效边界。"
    ])

theorem art40_restriction_double_gate_iff (law contrav : FactStatus) :
    (art40RestrictionPermissible.expected ⟨law, contrav⟩ = .established ↔
      law = .established ∧ contrav = .negated) ∧
    (art40RestrictionPermissible.expected ⟨law, contrav⟩ = .negated ↔
      law = .negated ∨ contrav = .established) := by
  exact ⟨unlessException_eq_established_iff law contrav, unlessException_eq_negated_iff law contrav⟩

theorem art40_covenant_conflict_blocks_even_statutory_restriction :
    art40RestrictionPermissible.expected ⟨.established, .established⟩ = .negated := by
  rfl

/-! ## 第 41 条：澳门特区法律保障的其他权利和自由 -/

/-- 第 41 条兜底权利保障核定事实。 -/
@[legal_model] structure Art41OtherRightsFacts where
  isMacaoResident : FactStatus
  guaranteedByMacaoSarLaw : FactStatus
  deriving DecidableEq, Repr

/-- 第 41 条：澳门居民享有澳门特区法律保障的其他权利和自由。 -/
@[legal_model] def art41OtherRightsGuaranteed : LegalModel (Art41OtherRightsFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 41) "1" "澳门居民享有澳门特别行政区法律保障的其他权利和自由。")
    "第三章基本权利清单为非穷尽列举，澳门居民依法同时享有澳门特区法律保障的其他权利和自由。"
    "具体权利内容以现行有效澳门特别行政区法律为据。"
    (fun f => FactStatus.and f.isMacaoResident f.guaranteedByMacaoSarLaw)

theorem art41_other_rights_iff (r g : FactStatus) :
    (art41OtherRightsGuaranteed.expected ⟨r, g⟩ = .established ↔
      r = .established ∧ g = .established) ∧
    (art41OtherRightsGuaranteed.expected ⟨r, g⟩ = .negated ↔
      r = .negated ∨ g = .negated) := by
  exact ⟨FactStatus.and_eq_established_iff r g, and_eq_negated_iff r g⟩

/-! ## 第 42 条：在澳门的葡萄牙后裔居民利益及习俗文化传统保护 -/

/-- 第 42 条葡萄牙后裔居民保护核定事实。 -/
@[legal_model] structure Art42PortugueseDescentFacts where
  isMacaoResidentOfPortugueseDescent : FactStatus
  interestsProtectedByLaw : FactStatus
  customsAndTraditionsRespected : FactStatus
  deriving DecidableEq, Repr

/-- 第 42 条：在澳门的葡萄牙后裔居民的利益依法受保护，其习俗和文化传统应受尊重。 -/
@[legal_model] def art42PortugueseDescentProtection :
    LegalModel (Art42PortugueseDescentFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 42) "1" "在澳门的葡萄牙后裔居民的利益依法受澳门特别行政区的保护，他们的习俗和文化传统应受尊重。")
    "对在澳门的葡萄牙后裔居民，须同时满足利益受依法保护和习俗文化传统受尊重两项要求。"
    "非葡萄牙后裔居民的权利适用本章一般条款，本函数返回 `.undetermined` 表示不属本条特定主体。"
    (fun f => whenStatus f.isMacaoResidentOfPortugueseDescent
      (FactStatus.and f.interestsProtectedByLaw f.customsAndTraditionsRespected)
      .undetermined)

theorem art42_portuguese_descent_requires_both (p i c : FactStatus) :
    (art42PortugueseDescentProtection.expected ⟨p, i, c⟩ = .established ↔
      p = .established ∧ i = .established ∧ c = .established) ∧
    (art42PortugueseDescentProtection.expected ⟨p, i, c⟩ = .negated ↔
      p = .established ∧ (i = .negated ∨ c = .negated)) := by
  cases p <;> cases i <;> cases c <;> decide

/-! ## 第 43 条：澳门境内非居民依法享有本章权利和自由 -/

/-- 第 43 条非居民享有本章权利核定事实。 -/
@[legal_model] structure Art43NonResidentRightsFacts where
  physicallyInMacaoSar : FactStatus
  isMacaoResident : FactStatus
  rightNotRestrictedToResidentsByLaw : FactStatus
  deriving DecidableEq, Repr

/-- 第 43 条：在澳门特区境内的澳门居民以外的其他人，依法享有本章规定的澳门居民的权利和自由。 -/
@[legal_model] def art43NonResidentRights : LegalModel (Art43NonResidentRightsFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 43) "1" "在澳门特别行政区境内的澳门居民以外的其他人，依法享有本章规定的澳门居民的权利和自由。")
    "位于澳门境内的非澳门居民，在不违背本法或法律专为居民/永久性居民设定资格限定（如第26条选举权）的前提下，依法享有第三章权利和自由。"
    "不在澳门境内的非居民不适用本条。"
    (fun f => FactStatus.all [
      f.physicallyInMacaoSar,
      FactStatus.not f.isMacaoResident,
      f.rightNotRestrictedToResidentsByLaw
    ])

theorem art43_non_resident_in_macao_enjoys_chapter3_rights (f : Art43NonResidentRightsFacts) :
    (art43NonResidentRights.expected f = .established ↔
      f.physicallyInMacaoSar = .established ∧
      f.isMacaoResident = .negated ∧
      f.rightNotRestrictedToResidentsByLaw = .established) ∧
    (art43NonResidentRights.expected f = .negated ↔
      f.physicallyInMacaoSar = .negated ∨
      f.isMacaoResident = .established ∨
      f.rightNotRestrictedToResidentsByLaw = .negated) := by
  cases f with
  | mk inM isR ok =>
    cases inM <;> cases isR <;> cases ok <;> decide

/-! ## 第 44 条：澳门居民和在澳门的其他人的守法义务 -/

/-- 第 44 条守法义务核定事实。 -/
@[legal_model] structure Art44DutyToObeyLawFacts where
  isMacaoResident : FactStatus
  otherPersonInMacao : FactStatus
  obeysLawsInForceInMacao : FactStatus
  deriving DecidableEq, Repr

/-- 第 44 条：澳门居民和在澳门的其他人有遵守澳门特区实行的法律的义务。 -/
@[legal_model] def art44DutyToObeyLaw : LegalModel (Art44DutyToObeyLawFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 44) "1" "澳门居民和在澳门的其他人有遵守澳门特别行政区实行的法律的义务。")
    "凡澳门居民或在澳门的其他人，均负有遵守澳门特别行政区实行的法律（参见第18条）的法定义务。"
    "既非澳门居民亦不在澳门境内者不落入本条主体范围（返回 `.undetermined`）。"
    (fun f =>
      let subjectInScope := FactStatus.or f.isMacaoResident f.otherPersonInMacao
      whenStatus subjectInScope f.obeysLawsInForceInMacao .undetermined)

theorem art44_both_residents_and_others_bound_to_obey (f : Art44DutyToObeyLawFacts) :
    art44DutyToObeyLaw.expected f =
      whenStatus (FactStatus.or f.isMacaoResident f.otherPersonInMacao) f.obeysLawsInForceInMacao .undetermined ∧
    art44DutyToObeyLaw.expected ⟨.established, f.otherPersonInMacao, f.obeysLawsInForceInMacao⟩ =
      f.obeysLawsInForceInMacao ∧
    art44DutyToObeyLaw.expected ⟨f.isMacaoResident, .established, f.obeysLawsInForceInMacao⟩ =
      f.obeysLawsInForceInMacao ∧
    art44DutyToObeyLaw.expected ⟨.negated, .negated, f.obeysLawsInForceInMacao⟩ = .undetermined := by
  cases f with
  | mk r o law =>
    cases r <;> cases o <;> cases law <;> decide

end CnLaw.Semantics.Constitutional.MacaoBasicLaw.FundamentalRights
