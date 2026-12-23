import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.Interpretation
import CnLaw.Semantics.Constitutional.PublicOffice.HkBasicLawCommon

/-!
# 《中华人民共和国香港特别行政区基本法》居民的基本权利和义务（第24至42条）

- **正式法名**：《中华人民共和国香港特别行政区基本法》（全国目录 `cn_02_017`）
- **版本与施行**：1990 年 4 月 4 日通过，1997 年 7 月 1 日施行（版本键 `1997-07-01`；
  原文逐字核对固定镜像 `lexifina/china-law@8cfb75cfc5/法律/香港特别行政区基本法`）。
- **已建模条款**：第三章居民的基本权利和义务（第 24 至 42 条），共 19 条。
- **阅读导航**：
  1. 第 24 条：六类永久性居民（含连续通常居住满七年、未满二十一周岁精确边界）、非永久性居民，
     以及第 24 条第 2 款第（三）项“出生时父母是否已具永久性居民身份”双候选解释分歧证明
     （`Interpretation.Candidate` + `DisagreeOn`）；
  2. 第 25 至 38 条：法律面前平等、永久性居民专属选举权与被选举权、九项表达结社罢工自由、
     人身自由与绝对禁止酷刑边界、住宅不受侵犯、通讯自由与公共安全/刑事追查法定程序双要件例外、
     迁徙与持有效证件离境免特别批准（除非受法律制止）、信仰与宗教自由、职业选择、学术文艺创作、
     秘密法律咨询与行政诉讼权、社会福利与劳工退休保障、婚姻与自愿生育、其他法定权利；
  3. 第 39 至 42 条：三类国际公约适用与权利限制“依法规定 + 不抵触第一款”双闸门、“新界”原居民合法传统权益、
     境内非居民依法享有本章权利、居民与在港其他人守法义务。
- **共用计算口径与边界**：
  - 全部事实要素采用三态 `FactStatus`，未知保持 `.undetermined`；年龄与连续居住年数采用精确自然数比较。
  - 第 24 条第 2 款第（三）项并列建模“宽泛字面读法”与“1999 年全国人大常委会释法读法（出生时父母双方或一方须已符合第（一）或（二）项）”
    两项 `Interpretation.Candidate`，标注为 `.unverified` 交由法学专家复核最终形式化映射定性。
-/

namespace CnLaw.Semantics.Constitutional.HongKongBasicLaw.FundamentalRights

open CnLaw CnLaw.Organization CnLaw.LegalModel CnLaw.Interpretation
open CnLaw.Semantics.Constitutional.HongKongBasicLaw

/-! ## 第 24 条：香港特别行政区永久性居民与非永久性居民（含第 2 款第（三）项双读法分歧证明） -/

/-- 第 24 条核定永久性居民与非永久性居民身份的外部事实记录。 -/
@[legal_model] structure Art24Facts where
  isChineseCitizen : FactStatus
  bornInHk : FactStatus
  continuousOrdinaryResidenceYears : Option Nat
  bornOutsideHk : FactStatus
  parentCat1Or2AtChildBirth : FactStatus
  parentCat1Or2Ever : FactStatus
  enteredHkWithValidTravelDoc : FactStatus
  tookHkAsPermanentPlaceOfResidence : FactStatus
  parentCat4 : FactStatus
  ageYears : Option Nat
  hadRightOfAbodeOnlyInHkBeforeEstablishment : FactStatus
  eligibleForHkIdCardWithoutRightOfAbode : FactStatus
  deriving DecidableEq, Repr

/-- 第 24 条判定结果：分别呈现六类永久性居民匹配（按出生时标准及宽泛字面标准区分第（三）项及第（六）项剩余排除）、居留权及非永久性居民状态。 -/
@[legal_model] structure Art24Outcome where
  cat1 : FactStatus
  cat2 : FactStatus
  cat3Npcsc1999Standard : FactStatus
  cat3LiteralBroadStandard : FactStatus
  cat4 : FactStatus
  cat5 : FactStatus
  cat6Npcsc1999Standard : FactStatus
  cat6LiteralBroadStandard : FactStatus
  permanentResidentNpcsc1999 : FactStatus
  permanentResidentLiteralBroad : FactStatus
  nonPermanentResident : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art24ResidencyStatus : LegalModel (Art24Facts → Art24Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 24) "2"
      "香港特别行政区永久性居民为：\n（一）在香港特别行政区成立以前或以后在香港出生的中国公民；\n（二）在香港特别行政区成立以前或以后在香港通常居住连续七年以上的中国公民；\n（三）第（一）、（二）两项所列居民在香港以外所生的中国籍子女；\n（四）在香港特别行政区成立以前或以后持有效旅行证件进入香港、在香港通常居住连续七年以上并以香港为永久居住地的非中国籍的人；\n（五）在香港特别行政区成立以前或以后第（四）项所列居民在香港所生的未满二十一周岁的子女；\n（六）第（一）至（五）项所列居民以外在香港特别行政区成立以前只在香港有居留权的人。")
    "第24条规定六类香港特别行政区永久性居民（均享有居留权及取得永久性居民身份证资格）以及无居留权的非永久性居民；其中第（二）、（四）项要求连续通常居住不少于7年，第（五）项要求未满21周岁（严格小于21）；第（三）项并列保留字面宽泛读法与1999年全国人大常委会释法“出生时父母已符合第（一）或（二）项”读法；第（六）项按对应读法严格排除已落入第（一）至（五）项的居民。"
    "第（三）项两读法在父母于子女出生后才取得第（二）项资格的情形下产生严格分歧；第（六）项作为剩余类别仅在对应读法下前五项皆否且成立前只在港有居留权时成立，若前五项任一项成立则排除第（六）项，若前五项无已成立项且存在未决项时保留未决。"
    (fun f =>
      let res7 := geNatStatus f.continuousOrdinaryResidenceYears 7
      let under21 := ltNatStatus f.ageYears 21
      let c1 := f.isChineseCitizen.and f.bornInHk
      let c2 := f.isChineseCitizen.and res7
      let c3Npcsc := FactStatus.all [f.isChineseCitizen, f.bornOutsideHk, f.parentCat1Or2AtChildBirth]
      let c3Broad := FactStatus.all [f.isChineseCitizen, f.bornOutsideHk, f.parentCat1Or2Ever]
      let c4 := FactStatus.all [f.isChineseCitizen.not, f.enteredHkWithValidTravelDoc, res7,
        f.tookHkAsPermanentPlaceOfResidence]
      let c5 := FactStatus.all [f.parentCat4, f.bornInHk, under21]
      let prior5Npcsc := c1.or (c2.or (c3Npcsc.or (c4.or c5)))
      let prior5Broad := c1.or (c2.or (c3Broad.or (c4.or c5)))
      let c6Npcsc := prior5Npcsc.not.and f.hadRightOfAbodeOnlyInHkBeforeEstablishment
      let c6Broad := prior5Broad.not.and f.hadRightOfAbodeOnlyInHkBeforeEstablishment
      let prNpcsc := prior5Npcsc.or f.hadRightOfAbodeOnlyInHkBeforeEstablishment
      let prBroad := prior5Broad.or f.hadRightOfAbodeOnlyInHkBeforeEstablishment
      let nonPr := f.eligibleForHkIdCardWithoutRightOfAbode.and prNpcsc.not
      ⟨c1, c2, c3Npcsc, c3Broad, c4, c5, c6Npcsc, c6Broad, prNpcsc, prBroad, nonPr⟩)
    (methods := [.literal, .systematic])
    (supporting := [
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 24) "1"
        "香港特别行政区居民，简称香港居民，包括永久性居民和非永久性居民。")
        "第1款确立永久性居民与非永久性居民二元分类。",
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 24) "3"
        "以上居民在香港特别行政区享有居留权和有资格依照香港特别行政区法律取得载明其居留权的永久性居民身份证。")
        "第3款赋予六类永久性居民居留权及永久性居民身份证资格。",
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 24) "4"
        "香港特别行政区非永久性居民为：有资格依照香港特别行政区法律取得香港居民身份证，但没有居留权的人。")
        "第4款界定非永久性居民。"
    ])
    (externalFacts := ["中国公民身份、出生地点、连续通常居住完整年数、有效旅行证件入境与永久居住地意愿、父母身份及出生时点、年龄及1997年前仅在港有居留权事实（第（六）项按对应读法自动排除前五项）"])

/-- 第 24 条第 2 款第（三）项双候选解释对：
第一分量为宽泛字面读法（不限定父母于子女出生时已满足第（一）或（二）项），
第二分量为 1999 年全国人大常委会释法读法（子女出生时父母双方或一方须已满足第（一）或（二）项）。
两候选各自的 `applies` 均要求对应父母资格事实已核定（`≠ .undetermined`），严格区分证据不足（业务三态保留 `.undetermined`、不落入实体否定比较域）与实体结论相反（一成一否）。 -/
@[legal_model] def art24Par3DualCandidates :
    LegalModel (Candidate Art24Facts × Candidate Art24Facts) :=
  art24ResidencyStatus.withExpected
    ({ id := "hkbl_art24_2_3_literal_broad"
       provisionId := "cn_02_017#art24p2i3"
       methods := [.literal]
       basis := { kind := .statutoryText
                  sourceTitle := "中华人民共和国香港特别行政区基本法第二十四条第二款第（三）项"
                  effectiveDate := some 19970701
                  scopeNote := "仅按正文未明示“出生时”时间限定作宽泛字面读法，且限定父母曾否符合资格已核定（非未定），供与1999年全国人大常委会释法对照。" }
       status := .unverified
       applies := fun f =>
         f.isChineseCitizen = .established ∧ f.bornOutsideHk = .established ∧
         f.parentCat1Or2Ever ≠ .undetermined
       holds := fun f => (art24ResidencyStatus.expected f).cat3LiteralBroadStandard = .established },
     { id := "hkbl_art24_2_3_npcsc_1999"
       provisionId := "cn_02_017#art24p2i3"
       methods := [.systematic, .historical]
       basis := { kind := .legislativeInterpretation
                  sourceTitle := "全国人民代表大会常务委员会关于《中华人民共和国香港特别行政区基本法》第二十二条第四款和第二十四条第二款第（三）项的解释"
                  effectiveDate := some 19990626
                  scopeNote := "明确无论在特区成立前或后出生，子女出生时父母双方或一方须已符合第（一）或（二）项条件；出生时资格材料缺失（`.undetermined`）不作实体否定而于业务三态保留未定。" }
       status := .unverified
       applies := fun f =>
         f.isChineseCitizen = .established ∧ f.bornOutsideHk = .established ∧
         f.parentCat1Or2AtChildBirth ≠ .undetermined
       holds := fun f => (art24ResidencyStatus.expected f).cat3Npcsc1999Standard = .established })
    "第24条第2款第（三）项并列保留宽泛字面候选解释与1999年全国人大常委会释法候选解释，限定两候选均在对应父母资格事实已核定时适用，避免将缺证（`.undetermined`）误报为实体否定。"
    "两候选状态均暂标 `.unverified`，不在形式化模型层替法学专家裁定最终审查结论；出生时资格资料缺失时业务输出 `cat3Npcsc1999Standard` 保持 `.undetermined`。"

/-- 非空真实体分歧定理：在两候选共同适用域（港外出生中国籍子女且两项父母资格事实均已核定）内，
当已查明子女出生时父母尚未符合第（一）或（二）项、其后才取得资格时，宽泛读法成立而 1999 年释法读法明确否定。 -/
theorem art24_par3_timing_divergence :
    DisagreeOn
      (fun f => art24Par3DualCandidates.expected.1.applies f ∧
        art24Par3DualCandidates.expected.2.applies f)
      art24Par3DualCandidates.expected.1.holds
      art24Par3DualCandidates.expected.2.holds := by
  refine ⟨⟨.established, .negated, some 0, .established, .negated, .established,
           .negated, .negated, .negated, some 10, .negated, .negated⟩,
          ⟨⟨rfl, rfl, by decide⟩, ⟨rfl, rfl, by decide⟩⟩, Or.inl ⟨?_, ?_⟩⟩
  · dsimp only [art24Par3DualCandidates, art24ResidencyStatus, LegalModel.withExpected,
      LegalModel.literal]
    decide
  · dsimp only [art24Par3DualCandidates, art24ResidencyStatus, LegalModel.withExpected,
      LegalModel.literal]
    decide

theorem art24_seven_year_and_under21_boundaries :
    (art24ResidencyStatus.expected
      ⟨.established, .negated, some 6, .negated, .negated, .negated,
       .negated, .negated, .negated, some 30, .negated, .negated⟩).cat2 = .negated ∧
    (art24ResidencyStatus.expected
      ⟨.established, .negated, some 7, .negated, .negated, .negated,
       .negated, .negated, .negated, some 30, .negated, .negated⟩).cat2 = .established ∧
    (art24ResidencyStatus.expected
      ⟨.negated, .established, some 0, .negated, .negated, .negated,
       .negated, .negated, .established, some 20, .negated, .negated⟩).cat5 = .established ∧
    (art24ResidencyStatus.expected
      ⟨.negated, .established, some 0, .negated, .negated, .negated,
       .negated, .negated, .established, some 21, .negated, .negated⟩).cat5 = .negated := by
  decide

/-- 第 24 条第 2 款第（六）项剩余排除定理：
（1）香港出生、连续居港 40 年的中国公民已属第（一）（二）项，两读法下第（六）项均为 `.negated` 而总永久性居民身份仍为 `.established`；
（2）前五项皆否且成立前仅在港有居留权时，第（六）项为 `.established`；
（3）前四项皆否、第（五）项因年龄未查明为 `.undetermined` 且历史居留权成立时，第（六）项保留 `.undetermined`。 -/
theorem art24_cat6_excludes_prior_five_categories :
    let hkBornChinese40 : Art24Facts :=
      ⟨.established, .established, some 40, .negated, .negated, .negated,
       .negated, .negated, .negated, some 40, .established, .negated⟩
    let pureResidual : Art24Facts :=
      ⟨.negated, .negated, some 0, .established, .negated, .negated,
       .negated, .negated, .negated, some 40, .established, .negated⟩
    let cat5Pending : Art24Facts :=
      ⟨.negated, .established, some 0, .negated, .negated, .negated,
       .negated, .negated, .established, none, .established, .negated⟩
    (art24ResidencyStatus.expected hkBornChinese40).cat1 = .established ∧
    (art24ResidencyStatus.expected hkBornChinese40).cat2 = .established ∧
    (art24ResidencyStatus.expected hkBornChinese40).cat6Npcsc1999Standard = .negated ∧
    (art24ResidencyStatus.expected hkBornChinese40).cat6LiteralBroadStandard = .negated ∧
    (art24ResidencyStatus.expected hkBornChinese40).permanentResidentNpcsc1999 = .established ∧
    (art24ResidencyStatus.expected pureResidual).cat6Npcsc1999Standard = .established ∧
    (art24ResidencyStatus.expected pureResidual).cat6LiteralBroadStandard = .established ∧
    (art24ResidencyStatus.expected cat5Pending).cat5 = .undetermined ∧
    (art24ResidencyStatus.expected cat5Pending).cat6Npcsc1999Standard = .undetermined ∧
    (art24ResidencyStatus.expected cat5Pending).cat6LiteralBroadStandard = .undetermined := by
  decide

/-! ## 第 25 至 38 条：香港居民的各项基本权利和自由 -/

/-- 第 25 条：法律面前一律平等要件。 -/
@[legal_model] structure Art25Facts where
  isHkResident : FactStatus
  subjectToDifferentialTreatment : FactStatus
  hasLawfulReasonableJustification : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art25EqualityBeforeLaw : LegalModel (Art25Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 25) "1" "香港居民在法律面前一律平等。")
    "对香港居民实施无合法合理正当理由的差别对待，违反第25条法律面前一律平等原则。"
    "具体差别对待是否具备合比例正当理由须结合第39条与司法审查标准由外部核定。"
    (fun f => f.isHkResident.not.or (f.subjectToDifferentialTreatment.not.or f.hasLawfulReasonableJustification))
    (externalFacts := ["当事人是否为香港居民", "是否遭受差别对待", "该差别对待是否具有合法合理正当理由"])

theorem art25_unjustified_differential_treatment_violates_equality (f : Art25Facts)
    (hres : f.isHkResident = .established)
    (hdiff : f.subjectToDifferentialTreatment = .established)
    (hnojust : f.hasLawfulReasonableJustification = .negated) :
    art25EqualityBeforeLaw.expected f = .negated := by
  simp [art25EqualityBeforeLaw, LegalModel.literal, hres, hdiff, hnojust, FactStatus.not, FactStatus.or]

/-- 第 26 条：香港特别行政区永久性居民依法享有选举权和被选举权要件。 -/
@[legal_model] structure Art26Facts where
  isHkPermanentResident : FactStatus
  meetsStatutoryElectoralConditions : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art26ElectoralRights : LegalModel (Art26Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 26) "1"
      "香港特别行政区永久性居民依法享有选举权和被选举权。")
    "选举权和被选举权以具备香港特别行政区永久性居民身份并符合选举法律规定为必要条件。"
    "区别于第25、27至38条惠及全体香港居民及第41条惠及在港其他人的权利，第26条限定主体为永久性居民。"
    (fun f => f.isHkPermanentResident.and f.meetsStatutoryElectoralConditions)
    (externalFacts := ["是否具备香港特别行政区永久性居民身份", "是否符合选举法律规定的年龄、登记及无丧失资格条件"])

theorem art26_requires_permanent_resident_status (f : Art26Facts)
    (hnonpr : f.isHkPermanentResident = .negated) :
    art26ElectoralRights.expected f = .negated := by
  simp [art26ElectoralRights, LegalModel.literal, hnonpr, fs_negated_and]

/-- 第 27 条明列的九项表达、结社、集会与工会罢工自由权利。 -/
@[legal_model, legal_non_action] inductive Art27Freedom where
  | speech
  | press
  | publication
  | association
  | assembly
  | procession
  | demonstration
  | tradeUnion
  | strike
  deriving DecidableEq, Repr

@[legal_model] def art27FreedomCatalog : LegalModel (List Art27Freedom) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 27) "1"
      "香港居民享有言论、新闻、出版的自由，结社、集会、游行、示威的自由，组织和参加工会、罢工的权利和自由。")
    "第27条明列言论、新闻、出版、结社、集会、游行、示威、组织和参加工会及罢工九项权利与自由。"
    "对该等自由之合法限制须同时符合第39条第2款依法规定且不抵触国际公约的双重门槛。"
    [.speech, .press, .publication, .association, .assembly, .procession,
     .demonstration, .tradeUnion, .strike]

@[legal_model] def art27FreedomTerms : LegalModel.EnumerationMapping art27FreedomCatalog :=
  art27FreedomCatalog.mapAtoms [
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

/-- 第 27 条：表达、结社与工会罢工自由保护判定要件。 -/
@[legal_model] structure Art27Facts where
  isHkResident : FactStatus
  freedom : Art27Freedom
  restricted : FactStatus
  restrictionPrescribedByLawAndArt39 : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art27FreedomProtection : LegalModel (Art27Facts → FactStatus) :=
  art27FreedomCatalog.withExpected
    (fun f =>
      let listed := FactStatus.ofBool (art27FreedomCatalog.expected.contains f.freedom)
      (f.isHkResident.and listed).not.or (f.restricted.not.or f.restrictionPrescribedByLawAndArt39))
    "对香港居民行使第27条明列九项自由施加限制时，须具备符合第39条的法定正当限制依据，否则构成侵害。"
    "不代替具体公安条例或工会法例下的个案合比例审查。"

theorem art27_unlawful_restriction_violates_freedom (f : Art27Facts)
    (hres : f.isHkResident = .established)
    (hrest : f.restricted = .established)
    (hunlaw : f.restrictionPrescribedByLawAndArt39 = .negated) :
    art27FreedomProtection.expected f = .negated := by
  have hmem : f.freedom ∈ art27FreedomCatalog.expected := by
    cases h : f.freedom <;> decide
  simp [art27FreedomProtection, LegalModel.withExpected, hmem, FactStatus.ofBool,
    hres, hrest, hunlaw, FactStatus.established_and, fs_not_established, fs_negated_or]

/-- 第 28 条：人身自由、禁止任意或非法拘捕搜查及绝对禁止酷刑要件。 -/
@[legal_model] structure Art28Facts where
  isHkResident : FactStatus
  arbitraryOrUnlawfulArrestDetentionOrImprisonment : FactStatus
  arbitraryOrUnlawfulBodySearchOrFreedomDeprivation : FactStatus
  tortureInflicted : FactStatus
  arbitraryOrUnlawfulLifeDeprivation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art28PersonalFreedom : LegalModel (Art28Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 28) "2"
      "香港居民不受任意或非法逮捕、拘留、监禁。禁止任意或非法搜查居民的身体、剥夺或限制居民的人身自由。禁止对居民施行酷刑、任意或非法剥夺居民的生命。")
    "禁止对香港居民实施任意或非法逮捕、拘留、监禁、搜查身体、剥夺或限制人身自由及任意或非法剥夺生命，且绝对禁止施行酷刑（酷刑无“合法/非任意”例外）。"
    "合法拘捕后的公正审判及无罪推定权另见第87条第2款。"
    (fun f =>
      f.isHkResident.not.or
        (FactStatus.all [
          f.arbitraryOrUnlawfulArrestDetentionOrImprisonment.not,
          f.arbitraryOrUnlawfulBodySearchOrFreedomDeprivation.not,
          f.tortureInflicted.not,
          f.arbitraryOrUnlawfulLifeDeprivation.not
        ]))
    (methods := [.literal, .systematic])
    (supporting := [
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 28) "1" "香港居民的人身自由不受侵犯。")
        "第1款确立香港居民人身自由不受侵犯总原则。"
    ])
    (externalFacts := ["当事人是否为香港居民", "是否存在任意或非法逮捕拘留监禁", "是否存在任意或非法搜查身体或剥夺限制人身自由", "是否施行酷刑", "是否存在任意或非法剥夺生命"])

theorem art28_torture_absolutely_violates_art28 (f : Art28Facts)
    (hres : f.isHkResident = .established) (htort : f.tortureInflicted = .established) :
    art28PersonalFreedom.expected f = .negated := by
  simp [art28PersonalFreedom, LegalModel.literal, hres, htort,
    FactStatus.not, fs_negated_or, FactStatus.all, fs_negated_and, fs_and_negated]

/-- 第 29 条：住宅和其他房屋不受侵犯要件。 -/
@[legal_model] structure Art29Facts where
  isHkResidentPremises : FactStatus
  searchedOrIntruded : FactStatus
  arbitraryOrUnlawful : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art29InviolabilityOfHome : LegalModel (Art29Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 29) "1"
      "香港居民的住宅和其他房屋不受侵犯。禁止任意或非法搜查、侵入居民的住宅和其他房屋。")
    "对香港居民住宅和其他房屋实施搜查或侵入，如属任意或非法即违反第29条。"
    "依法定手令或法定授权实施的非任意搜查不落入第29条禁止情形。"
    (fun f => (f.isHkResidentPremises.and f.searchedOrIntruded).not.or f.arbitraryOrUnlawful.not)
    (externalFacts := ["场所是否属香港居民住宅或其他房屋", "是否发生搜查或侵入", "该搜查或侵入是否属任意或非法"])

theorem art29_arbitrary_home_search_prohibited (f : Art29Facts)
    (hhome : f.isHkResidentPremises = .established)
    (hsearch : f.searchedOrIntruded = .established) :
    art29InviolabilityOfHome.expected f = .established ↔ f.arbitraryOrUnlawful = .negated := by
  simp [art29InviolabilityOfHome, LegalModel.literal, hhome, hsearch, FactStatus.established_and,
    fs_not_established, fs_negated_or, fs_not_eq_established_iff]

/-- 第 30 条：通讯自由和通讯秘密及唯一法定检查例外要件。 -/
@[legal_model] structure Art30Facts where
  isHkResidentCommunication : FactStatus
  inspectedOrInterfered : FactStatus
  forPublicSecurityNeed : FactStatus
  forCriminalInvestigationNeed : FactStatus
  byRelevantAuthorityPerLegalProcedure : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art30CommunicationPrivacy : LegalModel (Art30Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 30) "1"
      "香港居民的通讯自由和通讯秘密受法律的保护。除因公共安全和追查刑事犯罪的需要，由有关机关依照法律程序对通讯进行检查外，任何部门或个人不得以任何理由侵犯居民的通讯自由和通讯秘密。")
    "对香港居民通讯实施检查，仅在同时满足（一）因公共安全或追查刑事犯罪之需要且（二）由有关机关依照法律程序进行时方属合法例外；任何其他理由均构成侵犯。"
    "本条将公共安全需要与追查刑事犯罪需要作析取，与有关机关依法定程序作合取。"
    (fun f =>
      let validException :=
        (f.forPublicSecurityNeed.or f.forCriminalInvestigationNeed).and
          f.byRelevantAuthorityPerLegalProcedure
      (f.isHkResidentCommunication.and f.inspectedOrInterfered).not.or validException)
    (externalFacts := ["是否属香港居民通讯", "是否存在检查或侵犯行为", "是否因公共安全需要或追查刑事犯罪需要", "是否由有关机关依照法律程序进行"])

theorem art30_inspection_requires_statutory_ground_and_procedure (f : Art30Facts)
    (hcomm : f.isHkResidentCommunication = .established)
    (hinsp : f.inspectedOrInterfered = .established) :
    art30CommunicationPrivacy.expected f = .established ↔
      (f.forPublicSecurityNeed = .established ∨ f.forCriminalInvestigationNeed = .established) ∧
      f.byRelevantAuthorityPerLegalProcedure = .established := by
  simp [art30CommunicationPrivacy, LegalModel.literal, hcomm, hinsp, FactStatus.established_and,
    fs_not_established, fs_negated_or, FactStatus.and_eq_established_iff, fs_or_eq_established_iff]

/-- 第 31 条：迁徙、移居、旅行出入境自由与持有效证件离境免特别批准要件（末句覆盖香港居民及在港非居民有效证件持有人）。 -/
@[legal_model] structure Art31Facts where
  isHkResident : FactStatus
  isOtherPersonInHk : FactStatus
  holdsValidTravelDocument : FactStatus
  restrainedByLaw : FactStatus
  specialAuthorizationRequiredToLeave : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art31Outcome where
  residentMovementScope : FactStatus
  freeToLeaveWithoutSpecialAuth : FactStatus
  departureRuleCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art31FreedomOfMovement : LegalModel (Art31Facts → Art31Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 31) "1"
      "香港居民有在香港特别行政区境内迁徙的自由，有移居其他国家和地区的自由。香港居民有旅行和出入境的自由。有效旅行证件的持有人，除非受到法律制止，可自由离开香港特别行政区，无需特别批准。")
    "第31条前两句确立香港居民的迁徙、移居及旅行出入境自由；末句改以有效旅行证件持有人为主体（同时覆盖香港居民与依第41条在港的其他人），除非受到法律制止，均可自由离开香港特别行政区且无需特别批准。"
    "仅刻画离境自由与法定限制例外；入境管制另见第154条第2款及第22条第4款，在港非居民的第三章一般权利衔接见第41条。"
    (fun f =>
      let holderInHk := f.isHkResident.or f.isOtherPersonInHk
      let canLeave := FactStatus.all [holderInHk, f.holdsValidTravelDocument, f.restrainedByLaw.not]
      let compliant := canLeave.not.or f.specialAuthorizationRequiredToLeave.not
      ⟨f.isHkResident, canLeave, compliant⟩)
    (externalFacts := ["是否为香港居民", "是否为在香港特别行政区境内的非居民（如合法访客）", "是否持有有效旅行证件", "是否受到法律制止", "离境是否被要求取得特别批准"])

theorem art31_unrestrained_valid_holder_needs_no_special_auth (f : Art31Facts)
    (hsubj : f.isHkResident = .established ∨ f.isOtherPersonInHk = .established)
    (hdoc : f.holdsValidTravelDocument = .established)
    (hunrest : f.restrainedByLaw = .negated)
    (hreq : f.specialAuthorizationRequiredToLeave = .established) :
    (art31FreedomOfMovement.expected f).freeToLeaveWithoutSpecialAuth = .established ∧
    (art31FreedomOfMovement.expected f).departureRuleCompliant = .negated := by
  rcases hsubj with hres | hother
  · simp [art31FreedomOfMovement, LegalModel.literal, hres, hdoc, hunrest, hreq,
      fs_established_or, FactStatus.all, FactStatus.established_and, FactStatus.not, fs_negated_or]
  · simp [art31FreedomOfMovement, LegalModel.literal, hother, hdoc, hunrest, hreq,
      fs_or_established, FactStatus.all, FactStatus.established_and, FactStatus.not, fs_negated_or]

/-- 第 32 条：信仰自由与宗教信仰、公开传教及宗教活动自由要件。 -/
@[legal_model] structure Art32Facts where
  isHkResident : FactStatus
  conscienceProtected : FactStatus
  religiousBeliefProtected : FactStatus
  publicPreachingAndReligiousActivityProtected : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art32FreedomOfConscienceAndReligion : LegalModel (Art32Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 32) "1" "香港居民有信仰的自由。")
    "香港居民同时享有信仰自由、宗教信仰自由以及公开传教和举行、参加宗教活动的自由。"
    "宗教组织内部事务不干预、财产及办学社会服务另见第141条。"
    (fun f =>
      f.isHkResident.not.or
        (FactStatus.all [f.conscienceProtected, f.religiousBeliefProtected,
          f.publicPreachingAndReligiousActivityProtected]))
    (methods := [.literal, .systematic])
    (supporting := [
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 32) "2"
        "香港居民有宗教信仰的自由，有公开传教和举行、参加宗教活动的自由。")
        "第2款保障宗教信仰、公开传教及举行参加宗教活动自由。"
    ])
    (externalFacts := ["是否为香港居民", "信仰自由、宗教信仰自由及公开传教与宗教活动自由是否均受保障"])

theorem art32_requires_all_three_belief_dimensions (f : Art32Facts)
    (hres : f.isHkResident = .established) :
    art32FreedomOfConscienceAndReligion.expected f = .established ↔
      f.conscienceProtected = .established ∧
      f.religiousBeliefProtected = .established ∧
      f.publicPreachingAndReligiousActivityProtected = .established := by
  simp [art32FreedomOfConscienceAndReligion, LegalModel.literal, hres,
    FactStatus.not, fs_negated_or, FactStatus.all_eq_established_iff]

/-- 第 33 条：选择职业自由要件。 -/
@[legal_model] structure Art33Facts where
  isHkResident : FactStatus
  choiceRestricted : FactStatus
  lawfulQualificationOrArt39Basis : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art33ChoiceOfOccupation : LegalModel (Art33Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 33) "1" "香港居民有选择职业的自由。")
    "香港居民选择职业不受无合法依据之限制。"
    "专业执业资格评审制度另见第142条。"
    (fun f => f.isHkResident.not.or (f.choiceRestricted.not.or f.lawfulQualificationOrArt39Basis))
    (externalFacts := ["是否为香港居民", "选择职业是否受到限制", "该限制是否具备法定专业资格或第39条依据"])

theorem art33_unjustified_occupation_bar_violates_art33 (f : Art33Facts)
    (hres : f.isHkResident = .established)
    (hrest : f.choiceRestricted = .established) :
    art33ChoiceOfOccupation.expected f = .established ↔
      f.lawfulQualificationOrArt39Basis = .established := by
  simp [art33ChoiceOfOccupation, LegalModel.literal, hres, hrest, FactStatus.not, fs_negated_or]

/-- 第 34 条：学术研究、文学艺术创作和其他文化活动自由要件。 -/
@[legal_model] structure Art34Facts where
  isHkResident : FactStatus
  isAcademicLiteraryArtisticOrCulturalActivity : FactStatus
  freedomSafeguarded : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art34AcademicAndCulturalFreedom : LegalModel (Art34Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 34) "1"
      "香港居民有进行学术研究、文学艺术创作和其他文化活动的自由。")
    "香港居民从事学术研究、文学艺术创作及其他文化活动享有自由保障。"
    "院校自主性及作者权益法律保护分别见第137条与第140条。"
    (fun f => (f.isHkResident.and f.isAcademicLiteraryArtisticOrCulturalActivity).not.or f.freedomSafeguarded)
    (externalFacts := ["是否为香港居民", "是否属学术研究文学艺术创作或其他文化活动", "自由是否获得保障"])

theorem art34_protects_academic_and_cultural_activity (f : Art34Facts)
    (hres : f.isHkResident = .established)
    (hact : f.isAcademicLiteraryArtisticOrCulturalActivity = .established) :
    art34AcademicAndCulturalFreedom.expected f = .established ↔ f.freedomSafeguarded = .established := by
  simp [art34AcademicAndCulturalFreedom, LegalModel.literal, hres, hact,
    FactStatus.and, FactStatus.not, fs_negated_or]

/-- 第 35 条：秘密法律咨询、诉讼权、选任律师、司法补救及行政诉讼权要件。 -/
@[legal_model] structure Art35Facts where
  isHkResident : FactStatus
  confidentialLegalAdviceAccessible : FactStatus
  courtAccessAndLawyerChoiceAccessible : FactStatus
  judicialRemediesAccessible : FactStatus
  canSueExecutiveAuthoritiesAndPersonnel : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art35AccessToJusticeAndAdminLitigation : LegalModel (Art35Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 35) "1"
      "香港居民有权得到秘密法律咨询、向法院提起诉讼、选择律师及时保护自己的合法权益或在法庭上为其代理和获得司法补救。")
    "香港居民同时享有秘密法律咨询、向法院起诉、选任律师代理、获得司法补救以及对行政部门和行政人员行为向法院起诉之权利。"
    "不代替具体诉讼时效、司法复核许可程序或律师执业规则。"
    (fun f =>
      f.isHkResident.not.or
        (FactStatus.all [f.confidentialLegalAdviceAccessible, f.courtAccessAndLawyerChoiceAccessible,
          f.judicialRemediesAccessible, f.canSueExecutiveAuthoritiesAndPersonnel]))
    (methods := [.literal, .systematic])
    (supporting := [
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 35) "2"
        "香港居民有权对行政部门和行政人员的行为向法院提起诉讼。")
        "第2款明确对行政部门及行政人员行为的司法起诉权。"
    ])
    (externalFacts := ["是否为香港居民", "秘密法律咨询、诉诸法院选任律师、司法补救及对行政机关人员起诉权是否均获保障"])

theorem art35_requires_judicial_access_and_admin_suit_right (f : Art35Facts)
    (hres : f.isHkResident = .established) :
    art35AccessToJusticeAndAdminLitigation.expected f = .established ↔
      f.confidentialLegalAdviceAccessible = .established ∧
      f.courtAccessAndLawyerChoiceAccessible = .established ∧
      f.judicialRemediesAccessible = .established ∧
      f.canSueExecutiveAuthoritiesAndPersonnel = .established := by
  simp [art35AccessToJusticeAndAdminLitigation, LegalModel.literal, hres,
    FactStatus.not, fs_negated_or, FactStatus.all_eq_established_iff]

/-- 第 36 条：社会福利权利及劳工福利待遇与退休保障要件。 -/
@[legal_model] structure Art36Facts where
  isHkResident : FactStatus
  socialWelfareEnjoyedPerLaw : FactStatus
  isLabourForceMember : FactStatus
  welfareAndRetirementProtectedByLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art36SocialWelfareAndLabourSecurity : LegalModel (Art36Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 36) "1"
      "香港居民有依法享受社会福利的权利。劳工的福利待遇和退休保障受法律保护。")
    "香港居民依法享有社会福利权利，且劳工群体的福利待遇与退休保障受法律保护。"
    "社会福利政策的发展改进基础另见第145条。"
    (fun f =>
      let welfareGate := f.isHkResident.not.or f.socialWelfareEnjoyedPerLaw
      let labourGate := f.isLabourForceMember.not.or f.welfareAndRetirementProtectedByLaw
      welfareGate.and labourGate)
    (externalFacts := ["是否为香港居民及是否依法享有社会福利", "是否属劳工群体及其福利待遇与退休保障是否受法律保护"])

theorem art36_protects_resident_welfare_and_labour_retirement (f : Art36Facts)
    (hres : f.isHkResident = .established) (hlab : f.isLabourForceMember = .established) :
    art36SocialWelfareAndLabourSecurity.expected f = .established ↔
      f.socialWelfareEnjoyedPerLaw = .established ∧
      f.welfareAndRetirementProtectedByLaw = .established := by
  simp [art36SocialWelfareAndLabourSecurity, LegalModel.literal, hres, hlab,
    FactStatus.not, fs_negated_or, FactStatus.and_eq_established_iff]

/-- 第 37 条：婚姻自由和自愿生育权利要件。 -/
@[legal_model] structure Art37Facts where
  isHkResident : FactStatus
  marriageFreedomProtected : FactStatus
  voluntaryChildbearingRightProtected : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art37MarriageAndFamilyRight : LegalModel (Art37Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 37) "1"
      "香港居民的婚姻自由和自愿生育的权利受法律保护。")
    "香港居民同时享有受法律保护的婚姻自由与自愿生育权利。"
    "不涉及婚姻登记年龄或家庭法具体民事要件。"
    (fun f => f.isHkResident.not.or (f.marriageFreedomProtected.and f.voluntaryChildbearingRightProtected))
    (externalFacts := ["是否为香港居民", "婚姻自由与自愿生育权利是否受法律保护"])

theorem art37_protects_both_marriage_and_voluntary_birth (f : Art37Facts)
    (hres : f.isHkResident = .established) :
    art37MarriageAndFamilyRight.expected f = .established ↔
      f.marriageFreedomProtected = .established ∧
      f.voluntaryChildbearingRightProtected = .established := by
  simp [art37MarriageAndFamilyRight, LegalModel.literal, hres,
    FactStatus.not, fs_negated_or, FactStatus.and_eq_established_iff]

/-- 第 38 条：香港特区法律保障的其他权利和自由要件。 -/
@[legal_model] structure Art38Facts where
  isHkResident : FactStatus
  rightGuaranteedByHksarLaw : FactStatus
  actuallySafeguarded : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art38OtherStatutoryRights : LegalModel (Art38Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 38) "1"
      "香港居民享有香港特别行政区法律保障的其他权利和自由。")
    "凡香港特区法律另行保障的权利和自由，香港居民均依法享有而不限于基本法第三章明列项目。"
    "构成第三章权利目录的开放兜底条款，不自动创设未经特区法律确认的新权利。"
    (fun f => (f.isHkResident.and f.rightGuaranteedByHksarLaw).not.or f.actuallySafeguarded)
    (externalFacts := ["是否为香港居民", "该项权利是否由香港特区法律保障", "是否获实际保障"])

theorem art38_extends_to_other_hksar_law_rights (f : Art38Facts)
    (hres : f.isHkResident = .established) (hlaw : f.rightGuaranteedByHksarLaw = .established) :
    art38OtherStatutoryRights.expected f = .established ↔ f.actuallySafeguarded = .established := by
  simp [art38OtherStatutoryRights, LegalModel.literal, hres, hlaw,
    FactStatus.and, FactStatus.not, fs_negated_or]

/-! ## 第 39 至 42 条：国际公约限制红线、“新界”原居民、非居民与守法义务 -/

/-- 第 39 条明列的适用于香港的三类国际公约。 -/
@[legal_model, legal_non_action] inductive Art39InternationalCovenant where
  | iccpr
  | icescr
  | internationalLabourConventions
  deriving DecidableEq, Repr

@[legal_model] def art39Covenants : LegalModel (List Art39InternationalCovenant) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 39) "1"
      "《公民权利和政治权利国际公约》、《经济、社会与文化权利的国际公约》和国际劳工公约适用于香港的有关规定继续有效，通过香港特别行政区的法律予以实施。")
    "第39条第1款明列适用于香港并继续有效的三类国际公约，通过香港特区法律实施。"
    "仅限适用于香港的有关规定（包括既有保留条款），非无条件自动直接适用。"
    [.iccpr, .icescr, .internationalLabourConventions]

@[legal_model] def art39CovenantTerms : LegalModel.EnumerationMapping art39Covenants :=
  art39Covenants.mapAtoms [
    ("《公民权利和政治权利国际公约》", .iccpr),
    ("《经济、社会与文化权利的国际公约》", .icescr),
    ("国际劳工公约", .internationalLabourConventions)
  ]

/-- 第 39 条：权利限制的“依法规定”与“不抵触第一款国际公约规定”双重门槛要件。 -/
@[legal_model] structure Art39Facts where
  covenant : Art39InternationalCovenant
  restrictsHkResidentRight : FactStatus
  prescribedByLaw : FactStatus
  contravenesParagraph1Covenants : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art39RestrictionTwoProngGate : LegalModel (Art39Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 39) "2"
      "香港居民享有的权利和自由，除依法规定外不得限制，此种限制不得与本条第一款规定抵触。")
    "对香港居民权利和自由的任何限制，必须同时满足（一）依法规定且（二）不与第39条第1款所列国际公约适用于香港之有关规定相抵触。"
    "任一要件缺失或抵触即构成无效限制，未查明则保留未决。"
    (fun f =>
      let covValid := FactStatus.ofBool (art39Covenants.expected.contains f.covenant)
      let gate := f.restrictsHkResidentRight.not.or
        (f.prescribedByLaw.and f.contravenesParagraph1Covenants.not)
      covValid.and gate)
    (methods := [.literal, .systematic])
    (supporting := [art39Covenants.asRelatedSupport "第1款确定不得抵触的三类国际公约范围。"])
    (externalFacts := ["目标措施是否限制香港居民权利自由", "是否依法规定", "是否与第39条第1款国际公约有关规定相抵触"])

theorem art39_restriction_requires_both_legality_and_covenant_conformity (f : Art39Facts)
    (hrest : f.restrictsHkResidentRight = .established) :
    art39RestrictionTwoProngGate.expected f = .established ↔
      f.prescribedByLaw = .established ∧ f.contravenesParagraph1Covenants = .negated := by
  have hmem : f.covenant ∈ art39Covenants.expected := by
    cases h : f.covenant <;> decide
  simp [art39RestrictionTwoProngGate, LegalModel.literal, hmem, FactStatus.ofBool, hrest,
    FactStatus.established_and, fs_not_established, fs_negated_or,
    FactStatus.and_eq_established_iff, fs_not_eq_established_iff]

/-- 第 40 条：“新界”原居民合法传统权益保护要件。 -/
@[legal_model] structure Art40Facts where
  isNewTerritoriesIndigenousInhabitant : FactStatus
  isLawfulTraditionalRightOrInterest : FactStatus
  protectedByHksar : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art40NewTerritoriesIndigenousRights : LegalModel (Art40Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 40) "1"
      "“新界”原居民的合法传统权益受香港特别行政区的保护。")
    "同时具备“新界”原居民身份及合法传统权益属性的，受香港特别行政区保护。"
    "丁屋地与农村土地租金承继细则另见第122条。"
    (fun f => (f.isNewTerritoriesIndigenousInhabitant.and f.isLawfulTraditionalRightOrInterest).not.or
      f.protectedByHksar)
    (externalFacts := ["主体是否为“新界”原居民", "主张权益是否属合法传统权益", "香港特区是否予以保护"])

theorem art40_protects_lawful_traditional_rights (f : Art40Facts)
    (hind : f.isNewTerritoriesIndigenousInhabitant = .established)
    (hlaw : f.isLawfulTraditionalRightOrInterest = .established) :
    art40NewTerritoriesIndigenousRights.expected f = .established ↔ f.protectedByHksar = .established := by
  simp [art40NewTerritoriesIndigenousRights, LegalModel.literal, hind, hlaw,
    FactStatus.and, FactStatus.not, fs_negated_or]

/-- 第 41 条：香港特区境内非居民依法享有第三章权利自由要件。 -/
@[legal_model] structure Art41Facts where
  inHkTerritory : FactStatus
  isHkResident : FactStatus
  rightNotRestrictedToPermanentResidents : FactStatus
  enjoyedInAccordanceWithLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art41NonResidentRights : LegalModel (Art41Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 41) "1"
      "在香港特别行政区境内的香港居民以外的其他人，依法享有本章规定的香港居民的权利和自由。")
    "位于香港特区境内的非香港居民，对非专属于永久性居民之第三章权利和自由，依法同等享有。"
    "第26条选举权与被选举权明文限定为永久性居民专属，故需区分 `rightNotRestrictedToPermanentResidents`。"
    (fun f =>
      let applicable := FactStatus.all [f.inHkTerritory, f.isHkResident.not,
        f.rightNotRestrictedToPermanentResidents]
      applicable.not.or f.enjoyedInAccordanceWithLaw)
    (externalFacts := ["人员是否位于香港特区境内", "是否非香港居民", "涉案权利是否非永久性居民专属", "是否依法享有该权利"])

theorem art41_covers_non_residents_in_hk_territory (f : Art41Facts)
    (hin : f.inHkTerritory = .established)
    (hnonres : f.isHkResident = .negated)
    (hopen : f.rightNotRestrictedToPermanentResidents = .established) :
    art41NonResidentRights.expected f = .established ↔ f.enjoyedInAccordanceWithLaw = .established := by
  simp [art41NonResidentRights, LegalModel.literal, hin, hnonres, hopen,
    FactStatus.all, FactStatus.and, FactStatus.not, fs_negated_or]

/-- 第 31 条末句与第 41 条联动定理：
在港合法非居民访客持有效旅行证件且未受法律制止时，与同条件香港居民同样享有免特别批准离境资格，
对其加设特别批准构成违反第 31 条末句；若受法律制止则保留依法制止例外；未依法保障其非专属第三章权利同时违反第 41 条。 -/
theorem art31_art41_non_resident_visitor_departure_protection :
    let residentInput : Art31Facts := ⟨.established, .negated, .established, .negated, .established⟩
    let visitorInput : Art31Facts := ⟨.negated, .established, .established, .negated, .established⟩
    let restrainedVisitor : Art31Facts := ⟨.negated, .established, .established, .established, .established⟩
    (art31FreedomOfMovement.expected residentInput).freeToLeaveWithoutSpecialAuth = .established ∧
    (art31FreedomOfMovement.expected residentInput).departureRuleCompliant = .negated ∧
    (art31FreedomOfMovement.expected visitorInput).freeToLeaveWithoutSpecialAuth = .established ∧
    (art31FreedomOfMovement.expected visitorInput).departureRuleCompliant = .negated ∧
    (art31FreedomOfMovement.expected restrainedVisitor).freeToLeaveWithoutSpecialAuth = .negated ∧
    (art31FreedomOfMovement.expected restrainedVisitor).departureRuleCompliant = .established ∧
    art41NonResidentRights.expected ⟨.established, .negated, .established, .negated⟩ = .negated := by
  decide

/-- 第 42 条：香港居民和在港其他人的守法义务要件。 -/
@[legal_model] structure Art42Facts where
  isHkResident : FactStatus
  isOtherPersonInHk : FactStatus
  abidesByHksarApplicableLaws : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art42DutyToObeyLaw : LegalModel (Art42Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 42) "1"
      "香港居民和在香港的其他人有遵守香港特别行政区实行的法律的义务。")
    "凡香港居民或在港其他人，均负有遵守香港特区实行的法律之法定义务。"
    "在香港特区实行的法律范围由第18条界定。"
    (fun f => (f.isHkResident.or f.isOtherPersonInHk).not.or f.abidesByHksarApplicableLaws)
    (externalFacts := ["是否为香港居民", "是否为在香港的其他人", "是否遵守香港特区实行的法律"])

theorem art42_binds_both_residents_and_other_persons (f : Art42Facts)
    (hdisobey : f.abidesByHksarApplicableLaws = .negated) :
    (f.isHkResident = .established ∨ f.isOtherPersonInHk = .established) →
      art42DutyToObeyLaw.expected f = .negated := by
  intro h
  rcases h with hr | ho
  · simp [art42DutyToObeyLaw, LegalModel.literal, hr, hdisobey, fs_established_or, FactStatus.not, fs_negated_or]
  · simp [art42DutyToObeyLaw, LegalModel.literal, ho, hdisobey, fs_or_established, FactStatus.not, fs_negated_or]

/-! ## 全输出字段三态普遍刻画与双读法精确分歧域定理（第 24 至 42 条） -/

/-- 第 24 条第 2 款第（三）项双候选读法精确实体分歧域定理：
在两候选共同适用域（港外出生中国籍子女，且 `parentCat1Or2Ever` 与 `parentCat1Or2AtChildBirth` 均已核定而非 `.undetermined`）内，
两候选给出相反结论当且仅当恰有一方为 `.established` 而另一方明确为 `.negated`（且业务三态对应为一是、另一否）；
任一项父母资格事实处于 `.undetermined`（缺证待补）时不落入两候选共同适用域，不在候选比较层报告实体相反结论。 -/
theorem art24_par3_exact_disagreement_domain (f : Art24Facts)
    (h1 : art24Par3DualCandidates.expected.1.applies f)
    (h2 : art24Par3DualCandidates.expected.2.applies f) :
    ((art24Par3DualCandidates.expected.1.holds f ↔ ¬ art24Par3DualCandidates.expected.2.holds f) ↔
      ((f.parentCat1Or2Ever = .established ∧ f.parentCat1Or2AtChildBirth = .negated) ∨
       (f.parentCat1Or2AtChildBirth = .established ∧ f.parentCat1Or2Ever = .negated))) ∧
    ((art24Par3DualCandidates.expected.1.holds f ↔ ¬ art24Par3DualCandidates.expected.2.holds f) ↔
      (((art24ResidencyStatus.expected f).cat3LiteralBroadStandard = .established ∧
        (art24ResidencyStatus.expected f).cat3Npcsc1999Standard = .negated) ∨
       ((art24ResidencyStatus.expected f).cat3Npcsc1999Standard = .established ∧
        (art24ResidencyStatus.expected f).cat3LiteralBroadStandard = .negated))) := by
  rcases h1 with ⟨hc, hb, hever⟩
  rcases h2 with ⟨_, _, hbirth⟩
  simp only [art24Par3DualCandidates, art24ResidencyStatus, LegalModel.withExpected,
    LegalModel.literal, hc, hb, FactStatus.all, FactStatus.and] at *
  cases hev : f.parentCat1Or2Ever <;> cases hbi : f.parentCat1Or2AtChildBirth <;>
    simp [hev, hbi] at hever hbirth ⊢

/-- 第 24 条第 2 款第（三）项已定实体分歧、出生时缺证待核与同真三例对照（并附本人满 7 年居港不因第（三）项缺证受阻对照）：
固定港外出生中国籍子女且父母现已符合第（一）或（二）项（`parentCat1Or2Ever = .established`），仅变动 `parentCat1Or2AtChildBirth`：
1. 取 `.negated`（已查明出生时尚不符合，后来才符合）：两候选均适用，业务三态得（是、否），释法路径总永久居民资格为否，构成实质分歧；
2. 取 `.undetermined`（出生时资格材料缺失）：宽泛读法适用且成立，1999 释法候选不适用（不报告实体相反结论），业务输出 `cat3Npcsc1999Standard` 与总永久居民资格均保留 `.undetermined`；若本人另已连续通常居港满 7 年，则第（二）项成立、两路径总永久居民资格均为 `.established`；
3. 取 `.established`（已查明出生时即符合）：两候选均适用且同真，业务三态及两路径总永久居民资格均为 `.established`。 -/
theorem art24_par3_decided_vs_missing_evidence_cases :
    let fNeg : Art24Facts :=
      ⟨.established, .negated, some 0, .established, .negated, .established,
       .negated, .negated, .negated, some 10, .negated, .negated⟩
    let fUnk : Art24Facts :=
      ⟨.established, .negated, some 0, .established, .undetermined, .established,
       .negated, .negated, .negated, some 10, .negated, .negated⟩
    let fUnkRes7 : Art24Facts :=
      ⟨.established, .negated, some 7, .established, .undetermined, .established,
       .negated, .negated, .negated, some 10, .negated, .negated⟩
    let fEst : Art24Facts :=
      ⟨.established, .negated, some 0, .established, .established, .established,
       .negated, .negated, .negated, some 10, .negated, .negated⟩
    (art24Par3DualCandidates.expected.1.applies fNeg ∧
     art24Par3DualCandidates.expected.2.applies fNeg ∧
     art24Par3DualCandidates.expected.1.holds fNeg ∧
     ¬ art24Par3DualCandidates.expected.2.holds fNeg ∧
     (art24ResidencyStatus.expected fNeg).cat3LiteralBroadStandard = .established ∧
     (art24ResidencyStatus.expected fNeg).cat3Npcsc1999Standard = .negated ∧
     (art24ResidencyStatus.expected fNeg).permanentResidentNpcsc1999 = .negated) ∧
    (art24Par3DualCandidates.expected.1.applies fUnk ∧
     ¬ art24Par3DualCandidates.expected.2.applies fUnk ∧
     art24Par3DualCandidates.expected.1.holds fUnk ∧
     (art24ResidencyStatus.expected fUnk).cat3LiteralBroadStandard = .established ∧
     (art24ResidencyStatus.expected fUnk).cat3Npcsc1999Standard = .undetermined ∧
     (art24ResidencyStatus.expected fUnk).permanentResidentNpcsc1999 = .undetermined) ∧
    ((art24ResidencyStatus.expected fUnkRes7).cat3Npcsc1999Standard = .undetermined ∧
     (art24ResidencyStatus.expected fUnkRes7).cat2 = .established ∧
     (art24ResidencyStatus.expected fUnkRes7).permanentResidentNpcsc1999 = .established ∧
     (art24ResidencyStatus.expected fUnkRes7).permanentResidentLiteralBroad = .established) ∧
    (art24Par3DualCandidates.expected.1.applies fEst ∧
     art24Par3DualCandidates.expected.2.applies fEst ∧
     art24Par3DualCandidates.expected.1.holds fEst ∧
     art24Par3DualCandidates.expected.2.holds fEst ∧
     (art24ResidencyStatus.expected fEst).cat3LiteralBroadStandard = .established ∧
     (art24ResidencyStatus.expected fEst).cat3Npcsc1999Standard = .established ∧
     (art24ResidencyStatus.expected fEst).permanentResidentNpcsc1999 = .established) := by
  refine ⟨⟨⟨rfl, rfl, by decide⟩, ⟨rfl, rfl, by decide⟩, ?_, ?_, rfl, rfl, rfl⟩,
          ⟨⟨rfl, rfl, by decide⟩, ?_, ?_, rfl, rfl, rfl⟩,
          ⟨rfl, rfl, rfl, rfl⟩,
          ⟨⟨rfl, rfl, by decide⟩, ⟨rfl, rfl, by decide⟩, ?_, ?_, rfl, rfl, rfl⟩⟩
  · dsimp [art24Par3DualCandidates, art24ResidencyStatus, LegalModel.withExpected, LegalModel.literal]
    decide
  · dsimp [art24Par3DualCandidates, art24ResidencyStatus, LegalModel.withExpected, LegalModel.literal]
    decide
  · dsimp [art24Par3DualCandidates, art24ResidencyStatus, LegalModel.withExpected, LegalModel.literal]
    intro h; exact h.2.2 rfl
  · dsimp [art24Par3DualCandidates, art24ResidencyStatus, LegalModel.withExpected, LegalModel.literal]
    decide
  · dsimp [art24Par3DualCandidates, art24ResidencyStatus, LegalModel.withExpected, LegalModel.literal]
    decide
  · dsimp [art24Par3DualCandidates, art24ResidencyStatus, LegalModel.withExpected, LegalModel.literal]
    decide

theorem art24_full_tristate_spec (f : Art24Facts) :
    ((art24ResidencyStatus.expected f).cat1 = .established ↔
      f.isChineseCitizen = .established ∧ f.bornInHk = .established) ∧
    ((art24ResidencyStatus.expected f).cat1 = .negated ↔
      f.isChineseCitizen = .negated ∨ f.bornInHk = .negated) ∧
    ((art24ResidencyStatus.expected f).cat2 = .established ↔
      f.isChineseCitizen = .established ∧ ∃ n, f.continuousOrdinaryResidenceYears = some n ∧ 7 ≤ n) ∧
    ((art24ResidencyStatus.expected f).cat2 = .negated ↔
      f.isChineseCitizen = .negated ∨ ∃ n, f.continuousOrdinaryResidenceYears = some n ∧ n < 7) ∧
    ((art24ResidencyStatus.expected f).cat3Npcsc1999Standard = .established ↔
      f.isChineseCitizen = .established ∧ f.bornOutsideHk = .established ∧
      f.parentCat1Or2AtChildBirth = .established) ∧
    ((art24ResidencyStatus.expected f).cat3Npcsc1999Standard = .negated ↔
      f.isChineseCitizen = .negated ∨ f.bornOutsideHk = .negated ∨
      f.parentCat1Or2AtChildBirth = .negated) ∧
    ((art24ResidencyStatus.expected f).cat3LiteralBroadStandard = .established ↔
      f.isChineseCitizen = .established ∧ f.bornOutsideHk = .established ∧
      f.parentCat1Or2Ever = .established) ∧
    ((art24ResidencyStatus.expected f).cat3LiteralBroadStandard = .negated ↔
      f.isChineseCitizen = .negated ∨ f.bornOutsideHk = .negated ∨
      f.parentCat1Or2Ever = .negated) ∧
    ((art24ResidencyStatus.expected f).cat4 = .established ↔
      f.isChineseCitizen = .negated ∧ f.enteredHkWithValidTravelDoc = .established ∧
      (∃ n, f.continuousOrdinaryResidenceYears = some n ∧ 7 ≤ n) ∧
      f.tookHkAsPermanentPlaceOfResidence = .established) ∧
    ((art24ResidencyStatus.expected f).cat4 = .negated ↔
      f.isChineseCitizen = .established ∨ f.enteredHkWithValidTravelDoc = .negated ∨
      (∃ n, f.continuousOrdinaryResidenceYears = some n ∧ n < 7) ∨
      f.tookHkAsPermanentPlaceOfResidence = .negated) ∧
    ((art24ResidencyStatus.expected f).cat5 = .established ↔
      f.parentCat4 = .established ∧ f.bornInHk = .established ∧
      ∃ a, f.ageYears = some a ∧ a < 21) ∧
    ((art24ResidencyStatus.expected f).cat5 = .negated ↔
      f.parentCat4 = .negated ∨ f.bornInHk = .negated ∨
      ∃ a, f.ageYears = some a ∧ 21 ≤ a) ∧
    ((art24ResidencyStatus.expected f).cat6Npcsc1999Standard = .established ↔
      (art24ResidencyStatus.expected f).cat1 = .negated ∧
      (art24ResidencyStatus.expected f).cat2 = .negated ∧
      (art24ResidencyStatus.expected f).cat3Npcsc1999Standard = .negated ∧
      (art24ResidencyStatus.expected f).cat4 = .negated ∧
      (art24ResidencyStatus.expected f).cat5 = .negated ∧
      f.hadRightOfAbodeOnlyInHkBeforeEstablishment = .established) ∧
    ((art24ResidencyStatus.expected f).cat6Npcsc1999Standard = .negated ↔
      ((art24ResidencyStatus.expected f).cat1 = .established ∨
       (art24ResidencyStatus.expected f).cat2 = .established ∨
       (art24ResidencyStatus.expected f).cat3Npcsc1999Standard = .established ∨
       (art24ResidencyStatus.expected f).cat4 = .established ∨
       (art24ResidencyStatus.expected f).cat5 = .established) ∨
      f.hadRightOfAbodeOnlyInHkBeforeEstablishment = .negated) ∧
    ((art24ResidencyStatus.expected f).cat6LiteralBroadStandard = .established ↔
      (art24ResidencyStatus.expected f).cat1 = .negated ∧
      (art24ResidencyStatus.expected f).cat2 = .negated ∧
      (art24ResidencyStatus.expected f).cat3LiteralBroadStandard = .negated ∧
      (art24ResidencyStatus.expected f).cat4 = .negated ∧
      (art24ResidencyStatus.expected f).cat5 = .negated ∧
      f.hadRightOfAbodeOnlyInHkBeforeEstablishment = .established) ∧
    ((art24ResidencyStatus.expected f).cat6LiteralBroadStandard = .negated ↔
      ((art24ResidencyStatus.expected f).cat1 = .established ∨
       (art24ResidencyStatus.expected f).cat2 = .established ∨
       (art24ResidencyStatus.expected f).cat3LiteralBroadStandard = .established ∨
       (art24ResidencyStatus.expected f).cat4 = .established ∨
       (art24ResidencyStatus.expected f).cat5 = .established) ∨
      f.hadRightOfAbodeOnlyInHkBeforeEstablishment = .negated) ∧
    ((art24ResidencyStatus.expected f).permanentResidentNpcsc1999 =
      ((art24ResidencyStatus.expected f).cat1.or
        ((art24ResidencyStatus.expected f).cat2.or
          ((art24ResidencyStatus.expected f).cat3Npcsc1999Standard.or
            ((art24ResidencyStatus.expected f).cat4.or (art24ResidencyStatus.expected f).cat5)))).or
        f.hadRightOfAbodeOnlyInHkBeforeEstablishment) ∧
    ((art24ResidencyStatus.expected f).permanentResidentLiteralBroad =
      ((art24ResidencyStatus.expected f).cat1.or
        ((art24ResidencyStatus.expected f).cat2.or
          ((art24ResidencyStatus.expected f).cat3LiteralBroadStandard.or
            ((art24ResidencyStatus.expected f).cat4.or (art24ResidencyStatus.expected f).cat5)))).or
        f.hadRightOfAbodeOnlyInHkBeforeEstablishment) ∧
    ((art24ResidencyStatus.expected f).nonPermanentResident =
      f.eligibleForHkIdCardWithoutRightOfAbode.and
        (art24ResidencyStatus.expected f).permanentResidentNpcsc1999.not) := by
  simp [art24ResidencyStatus, LegalModel.literal, FactStatus.and_eq_established_iff,
    fs_and_eq_negated_iff, FactStatus.all_eq_established_iff,
    fs_all_cons_eq_negated_iff, fs_all_nil_eq_negated_iff,
    fs_or_eq_established_iff, FactStatus.or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff, geNatStatus_spec, ltNatStatus_spec,
    and_assoc, or_assoc]

theorem art25_to_art42_full_tristate_spec
    (f25 : Art25Facts) (f26 : Art26Facts) (f27 : Art27Facts) (f28 : Art28Facts)
    (f29 : Art29Facts) (f30 : Art30Facts) (f31 : Art31Facts) (f32 : Art32Facts)
    (f33 : Art33Facts) (f34 : Art34Facts) (f35 : Art35Facts) (f36 : Art36Facts)
    (f37 : Art37Facts) (f38 : Art38Facts) (f39 : Art39Facts) (f40 : Art40Facts)
    (f41 : Art41Facts) (f42 : Art42Facts) :
    (art25EqualityBeforeLaw.expected f25 = .negated ↔
      f25.isHkResident = .established ∧ f25.subjectToDifferentialTreatment = .established ∧
      f25.hasLawfulReasonableJustification = .negated) ∧
    (art26ElectoralRights.expected f26 = .established ↔
      f26.isHkPermanentResident = .established ∧ f26.meetsStatutoryElectoralConditions = .established) ∧
    (art26ElectoralRights.expected f26 = .negated ↔
      f26.isHkPermanentResident = .negated ∨ f26.meetsStatutoryElectoralConditions = .negated) ∧
    (art27FreedomProtection.expected f27 = .negated ↔
      f27.isHkResident = .established ∧ f27.restricted = .established ∧
      f27.restrictionPrescribedByLawAndArt39 = .negated) ∧
    (art28PersonalFreedom.expected f28 = .negated ↔
      f28.isHkResident = .established ∧
      (f28.arbitraryOrUnlawfulArrestDetentionOrImprisonment = .established ∨
       f28.arbitraryOrUnlawfulBodySearchOrFreedomDeprivation = .established ∨
       f28.tortureInflicted = .established ∨
       f28.arbitraryOrUnlawfulLifeDeprivation = .established)) ∧
    (art29InviolabilityOfHome.expected f29 = .negated ↔
      (f29.isHkResidentPremises = .established ∧ f29.searchedOrIntruded = .established) ∧
      f29.arbitraryOrUnlawful = .established) ∧
    (art30CommunicationPrivacy.expected f30 = .negated ↔
      (f30.isHkResidentCommunication = .established ∧ f30.inspectedOrInterfered = .established) ∧
      ((f30.forPublicSecurityNeed = .negated ∧ f30.forCriminalInvestigationNeed = .negated) ∨
       f30.byRelevantAuthorityPerLegalProcedure = .negated)) ∧
    ((art31FreedomOfMovement.expected f31).residentMovementScope = f31.isHkResident) ∧
    ((art31FreedomOfMovement.expected f31).freeToLeaveWithoutSpecialAuth = .established ↔
      (f31.isHkResident = .established ∨ f31.isOtherPersonInHk = .established) ∧
      f31.holdsValidTravelDocument = .established ∧
      f31.restrainedByLaw = .negated) ∧
    ((art31FreedomOfMovement.expected f31).freeToLeaveWithoutSpecialAuth = .negated ↔
      (f31.isHkResident = .negated ∧ f31.isOtherPersonInHk = .negated) ∨
      f31.holdsValidTravelDocument = .negated ∨
      f31.restrainedByLaw = .established) ∧
    ((art31FreedomOfMovement.expected f31).departureRuleCompliant = .negated ↔
      ((f31.isHkResident = .established ∨ f31.isOtherPersonInHk = .established) ∧
        f31.holdsValidTravelDocument = .established ∧
        f31.restrainedByLaw = .negated) ∧ f31.specialAuthorizationRequiredToLeave = .established) ∧
    (art32FreedomOfConscienceAndReligion.expected f32 = .negated ↔
      f32.isHkResident = .established ∧
      (f32.conscienceProtected = .negated ∨ f32.religiousBeliefProtected = .negated ∨
       f32.publicPreachingAndReligiousActivityProtected = .negated)) ∧
    (art33ChoiceOfOccupation.expected f33 = .negated ↔
      f33.isHkResident = .established ∧ f33.choiceRestricted = .established ∧
      f33.lawfulQualificationOrArt39Basis = .negated) ∧
    (art34AcademicAndCulturalFreedom.expected f34 = .negated ↔
      (f34.isHkResident = .established ∧ f34.isAcademicLiteraryArtisticOrCulturalActivity = .established) ∧
      f34.freedomSafeguarded = .negated) ∧
    (art35AccessToJusticeAndAdminLitigation.expected f35 = .negated ↔
      f35.isHkResident = .established ∧
      (f35.confidentialLegalAdviceAccessible = .negated ∨
       f35.courtAccessAndLawyerChoiceAccessible = .negated ∨
       f35.judicialRemediesAccessible = .negated ∨
       f35.canSueExecutiveAuthoritiesAndPersonnel = .negated)) ∧
    (art36SocialWelfareAndLabourSecurity.expected f36 = .negated ↔
      (f36.isHkResident = .established ∧ f36.socialWelfareEnjoyedPerLaw = .negated) ∨
      (f36.isLabourForceMember = .established ∧ f36.welfareAndRetirementProtectedByLaw = .negated)) ∧
    (art37MarriageAndFamilyRight.expected f37 = .negated ↔
      f37.isHkResident = .established ∧
      (f37.marriageFreedomProtected = .negated ∨ f37.voluntaryChildbearingRightProtected = .negated)) ∧
    (art38OtherStatutoryRights.expected f38 = .negated ↔
      (f38.isHkResident = .established ∧ f38.rightGuaranteedByHksarLaw = .established) ∧
      f38.actuallySafeguarded = .negated) ∧
    (art39RestrictionTwoProngGate.expected f39 = .negated ↔
      f39.restrictsHkResidentRight = .established ∧
      (f39.prescribedByLaw = .negated ∨ f39.contravenesParagraph1Covenants = .established)) ∧
    (art40NewTerritoriesIndigenousRights.expected f40 = .negated ↔
      (f40.isNewTerritoriesIndigenousInhabitant = .established ∧
        f40.isLawfulTraditionalRightOrInterest = .established) ∧
      f40.protectedByHksar = .negated) ∧
    (art41NonResidentRights.expected f41 = .negated ↔
      (f41.inHkTerritory = .established ∧ f41.isHkResident = .negated ∧
        f41.rightNotRestrictedToPermanentResidents = .established) ∧
      f41.enjoyedInAccordanceWithLaw = .negated) ∧
    (art42DutyToObeyLaw.expected f42 = .negated ↔
      (f42.isHkResident = .established ∨ f42.isOtherPersonInHk = .established) ∧
      f42.abidesByHksarApplicableLaws = .negated) := by
  have h27 : f27.freedom ∈ art27FreedomCatalog.expected := by cases h : f27.freedom <;> decide
  have h39 : f39.covenant ∈ art39Covenants.expected := by cases h : f39.covenant <;> decide
  simp [art25EqualityBeforeLaw, art26ElectoralRights, art27FreedomProtection,
    art28PersonalFreedom, art29InviolabilityOfHome, art30CommunicationPrivacy,
    art31FreedomOfMovement, art32FreedomOfConscienceAndReligion, art33ChoiceOfOccupation,
    art34AcademicAndCulturalFreedom, art35AccessToJusticeAndAdminLitigation,
    art36SocialWelfareAndLabourSecurity, art37MarriageAndFamilyRight, art38OtherStatutoryRights,
    art39RestrictionTwoProngGate, art40NewTerritoriesIndigenousRights, art41NonResidentRights,
    art42DutyToObeyLaw, LegalModel.literal, LegalModel.withExpected, h27, h39, FactStatus.ofBool,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.all_eq_established_iff, fs_all_cons_eq_negated_iff, fs_all_nil_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff, FactStatus.and_established,
    FactStatus.established_and]

theorem art25_to_art42_full_established_spec
    (f25 : Art25Facts) (f27 : Art27Facts) (f28 : Art28Facts)
    (f29 : Art29Facts) (f30 : Art30Facts) (f31 : Art31Facts) (f32 : Art32Facts)
    (f33 : Art33Facts) (f34 : Art34Facts) (f35 : Art35Facts) (f36 : Art36Facts)
    (f37 : Art37Facts) (f38 : Art38Facts) (f39 : Art39Facts) (f40 : Art40Facts)
    (f41 : Art41Facts) (f42 : Art42Facts) :
    (art25EqualityBeforeLaw.expected f25 = .established ↔
      f25.isHkResident = .negated ∨ f25.subjectToDifferentialTreatment = .negated ∨
      f25.hasLawfulReasonableJustification = .established) ∧
    (art27FreedomProtection.expected f27 = .established ↔
      f27.isHkResident = .negated ∨ f27.restricted = .negated ∨
      f27.restrictionPrescribedByLawAndArt39 = .established) ∧
    (art28PersonalFreedom.expected f28 = .established ↔
      f28.isHkResident = .negated ∨
      (f28.arbitraryOrUnlawfulArrestDetentionOrImprisonment = .negated ∧
       f28.arbitraryOrUnlawfulBodySearchOrFreedomDeprivation = .negated ∧
       f28.tortureInflicted = .negated ∧
       f28.arbitraryOrUnlawfulLifeDeprivation = .negated)) ∧
    (art29InviolabilityOfHome.expected f29 = .established ↔
      (f29.isHkResidentPremises = .negated ∨ f29.searchedOrIntruded = .negated) ∨
      f29.arbitraryOrUnlawful = .negated) ∧
    (art30CommunicationPrivacy.expected f30 = .established ↔
      (f30.isHkResidentCommunication = .negated ∨ f30.inspectedOrInterfered = .negated) ∨
      ((f30.forPublicSecurityNeed = .established ∨ f30.forCriminalInvestigationNeed = .established) ∧
       f30.byRelevantAuthorityPerLegalProcedure = .established)) ∧
    ((art31FreedomOfMovement.expected f31).departureRuleCompliant = .established ↔
      ((f31.isHkResident = .negated ∧ f31.isOtherPersonInHk = .negated) ∨
        f31.holdsValidTravelDocument = .negated ∨
        f31.restrainedByLaw = .established) ∨ f31.specialAuthorizationRequiredToLeave = .negated) ∧
    (art32FreedomOfConscienceAndReligion.expected f32 = .established ↔
      f32.isHkResident = .negated ∨
      (f32.conscienceProtected = .established ∧ f32.religiousBeliefProtected = .established ∧
       f32.publicPreachingAndReligiousActivityProtected = .established)) ∧
    (art33ChoiceOfOccupation.expected f33 = .established ↔
      f33.isHkResident = .negated ∨ f33.choiceRestricted = .negated ∨
      f33.lawfulQualificationOrArt39Basis = .established) ∧
    (art34AcademicAndCulturalFreedom.expected f34 = .established ↔
      (f34.isHkResident = .negated ∨ f34.isAcademicLiteraryArtisticOrCulturalActivity = .negated) ∨
      f34.freedomSafeguarded = .established) ∧
    (art35AccessToJusticeAndAdminLitigation.expected f35 = .established ↔
      f35.isHkResident = .negated ∨
      (f35.confidentialLegalAdviceAccessible = .established ∧
       f35.courtAccessAndLawyerChoiceAccessible = .established ∧
       f35.judicialRemediesAccessible = .established ∧
       f35.canSueExecutiveAuthoritiesAndPersonnel = .established)) ∧
    (art36SocialWelfareAndLabourSecurity.expected f36 = .established ↔
      (f36.isHkResident = .negated ∨ f36.socialWelfareEnjoyedPerLaw = .established) ∧
      (f36.isLabourForceMember = .negated ∨ f36.welfareAndRetirementProtectedByLaw = .established)) ∧
    (art37MarriageAndFamilyRight.expected f37 = .established ↔
      f37.isHkResident = .negated ∨
      (f37.marriageFreedomProtected = .established ∧ f37.voluntaryChildbearingRightProtected = .established)) ∧
    (art38OtherStatutoryRights.expected f38 = .established ↔
      (f38.isHkResident = .negated ∨ f38.rightGuaranteedByHksarLaw = .negated) ∨
      f38.actuallySafeguarded = .established) ∧
    (art39RestrictionTwoProngGate.expected f39 = .established ↔
      f39.restrictsHkResidentRight = .negated ∨
      (f39.prescribedByLaw = .established ∧ f39.contravenesParagraph1Covenants = .negated)) ∧
    (art40NewTerritoriesIndigenousRights.expected f40 = .established ↔
      (f40.isNewTerritoriesIndigenousInhabitant = .negated ∨
        f40.isLawfulTraditionalRightOrInterest = .negated) ∨
      f40.protectedByHksar = .established) ∧
    (art41NonResidentRights.expected f41 = .established ↔
      (f41.inHkTerritory = .negated ∨ f41.isHkResident = .established ∨
        f41.rightNotRestrictedToPermanentResidents = .negated) ∨
      f41.enjoyedInAccordanceWithLaw = .established) ∧
    (art42DutyToObeyLaw.expected f42 = .established ↔
      (f42.isHkResident = .negated ∧ f42.isOtherPersonInHk = .negated) ∨
      f42.abidesByHksarApplicableLaws = .established) := by
  have h27 : f27.freedom ∈ art27FreedomCatalog.expected := by cases h : f27.freedom <;> decide
  have h39 : f39.covenant ∈ art39Covenants.expected := by cases h : f39.covenant <;> decide
  simp [art25EqualityBeforeLaw, art27FreedomProtection,
    art28PersonalFreedom, art29InviolabilityOfHome, art30CommunicationPrivacy,
    art31FreedomOfMovement, art32FreedomOfConscienceAndReligion, art33ChoiceOfOccupation,
    art34AcademicAndCulturalFreedom, art35AccessToJusticeAndAdminLitigation,
    art36SocialWelfareAndLabourSecurity, art37MarriageAndFamilyRight, art38OtherStatutoryRights,
    art39RestrictionTwoProngGate, art40NewTerritoriesIndigenousRights, art41NonResidentRights,
    art42DutyToObeyLaw, LegalModel.literal, LegalModel.withExpected, h27, h39, FactStatus.ofBool,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.all_eq_established_iff, fs_all_cons_eq_negated_iff, fs_all_nil_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff, FactStatus.and_established,
    FactStatus.established_and]

/-! ## 匿名临界回归样例 -/

example : art30CommunicationPrivacy.expected ⟨.established, .established, .established, .negated, .established⟩ = .established := by decide
example : art30CommunicationPrivacy.expected ⟨.established, .established, .negated, .negated, .established⟩ = .negated := by decide
example : art30CommunicationPrivacy.expected ⟨.established, .established, .established, .negated, .undetermined⟩ = .undetermined := by decide
example : art39RestrictionTwoProngGate.expected ⟨.iccpr, .established, .established, .established⟩ = .negated := by decide

end CnLaw.Semantics.Constitutional.HongKongBasicLaw.FundamentalRights
