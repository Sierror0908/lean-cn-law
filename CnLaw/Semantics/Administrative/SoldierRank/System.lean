import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《全国人民代表大会常务委员会关于中国人民解放军现役士兵衔级制度的决定》（2022-02-28 通过，2022-03-31 施行）

## 法源与核对口径
- 法律标识：`cn_04_077`（全国人大常委会现行有效法律目录行政法类第 77 号，无分条正文结构 `cn_04_077#body`，共 18 段）。
- 官方发布来源：国家法律法规数据库（`flk_id: ff8081817f3acaef017f400516e50556`，
  `https://flk.npc.gov.cn/detail2.html?ZmY4MDgxODE3ZjNhY2FlZjAxN2Y0MDA1MTZlNTA1NTY=`），
  与仓库固定镜像 `lexifina/china-law@8cfb75cf`（`决定/2022/全国人民代表大会常务委员会关于中国人民解放军现役士兵衔级制度的决定.md`）逐字核对一致。

## 建模导航与核心边界
1. **适用主体与施行时间（导言、第九条、第十条）**：覆盖中国人民解放军现役士兵及转致适用的中国人民武装警察部队现役警士、义务兵；施行日为 2022 年 3 月 31 日（`20220331`），施行前日（`20220330`）不适用，主体或日期未核定时保持 `FactStatus.undetermined`。
2. **士兵军衔体系与三等七衔/二衔层序（第一条第 2 款、第二条、第三条）**：严格刻画军士三等七衔（高级/中级/初级；一级军士长至下士）与义务兵二衔（上等兵、列兵），并证明极值与等次单调性。
3. **跨类别比较的多解释显性对照（反隐藏冲突铁律）**：本决定第二条与第三条分别在军士内部与义务兵内部确定高低次序，正文未明文写出“军士军衔高于义务兵军衔”；本模块并列建模纯文本分域比较（`compareRankLiteral`）与结合军制体系的九衔统一排序（`compareRankUnified`），并以 `Interpretation.DisagreeOn` 显性证出两者在“下士 vs 上等兵”情形下的分歧。
4. **上下级判定与职务隶属翻转例外（第五条）**：军衔高低决定一般上下级关系；军衔高者在职务上隶属于军衔低者时，翻转由职务高者为上级；职务隶属关系未核定时拒绝默认推定；同时按反隐藏冲突铁律显性证明第五条正文未规定同衔士兵间的上下级判定（2025 年《内务条令》第三十二条另有规定）。
5. **军种冠名、授晋依据、佩带义务与中央军委授权保留事项（第四、六、七、八条）**：完整映射法定动作、授晋三项依据及中央军委制定权清单；第八条含“等管理制度”开放兜底，未列入清单不推定中央军委无权规定。
-/

namespace CnLaw.Semantics.Administrative.SoldierRank

open CnLaw CnLaw.Organization CnLaw.Interpretation

/-! ## 法源原文声明（`cn_04_077`，2022-02-28 通过版） -/

@[legal_source] def srcPreamble : LawSource.SourceText where
  provision := ⟨.registered "cn_04_077", "2022-02-28", ArticleId.body, "2"⟩
  quotation := "为了深化国防和军队改革，加强军队的指挥和管理，推进国防和军队现代化，根据宪法，现就中国人民解放军现役士兵衔级制度作如下决定："

@[legal_source] def srcItem1p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_077", "2022-02-28", ArticleId.body, "4"⟩
  quotation := "士兵军衔分为军士军衔、义务兵军衔。"

@[legal_source] def srcItem2Lead : LawSource.SourceText where
  provision := ⟨.registered "cn_04_077", "2022-02-28", ArticleId.body, "5"⟩
  quotation := "二、军士军衔设三等七衔："

@[legal_source] def srcItem2Senior : LawSource.SourceText where
  provision := ⟨.registered "cn_04_077", "2022-02-28", ArticleId.body, "6"⟩
  quotation := "（一）高级军士：一级军士长、二级军士长、三级军士长；"

@[legal_source] def srcItem2Intermediate : LawSource.SourceText where
  provision := ⟨.registered "cn_04_077", "2022-02-28", ArticleId.body, "7"⟩
  quotation := "（二）中级军士：一级上士、二级上士；"

@[legal_source] def srcItem2Junior : LawSource.SourceText where
  provision := ⟨.registered "cn_04_077", "2022-02-28", ArticleId.body, "8"⟩
  quotation := "（三）初级军士：中士、下士。"

@[legal_source] def srcItem2Extremes : LawSource.SourceText where
  provision := ⟨.registered "cn_04_077", "2022-02-28", ArticleId.body, "9"⟩
  quotation := "军士军衔中，一级军士长为最高军衔，下士为最低军衔。"

@[legal_source] def srcItem3 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_077", "2022-02-28", ArticleId.body, "10"⟩
  quotation := "三、义务兵军衔由高至低分为上等兵、列兵。"

@[legal_source] def srcItem4 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_077", "2022-02-28", ArticleId.body, "11"⟩
  quotation := "四、士兵军衔按照军种划分种类，在军衔前冠以军种名称。"

@[legal_source] def srcItem5 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_077", "2022-02-28", ArticleId.body, "12"⟩
  quotation := "五、军衔高的士兵与军衔低的士兵，军衔高的为上级。军衔高的士兵在职务上隶属于军衔低的士兵的，职务高的为上级。"

@[legal_source] def srcItem6 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_077", "2022-02-28", ArticleId.body, "13"⟩
  quotation := "六、士兵军衔的授予、晋升，以本人任职岗位、德才表现和服役贡献为依据。"

@[legal_source] def srcItem7p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_077", "2022-02-28", ArticleId.body, "14"⟩
  quotation := "七、士兵军衔的标志式样和佩带办法，由中央军事委员会规定。"

@[legal_source] def srcItem7p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_077", "2022-02-28", ArticleId.body, "15"⟩
  quotation := "士兵必须按照规定佩带与其军衔相符的军衔标志。"

@[legal_source] def srcItem8 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_077", "2022-02-28", ArticleId.body, "16"⟩
  quotation := "八、士兵服现役的衔级年限和军衔授予、晋升、降级、剥夺以及培训、考核、任用等管理制度，由中央军事委员会规定。"

@[legal_source] def srcItem9 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_077", "2022-02-28", ArticleId.body, "17"⟩
  quotation := "九、中国人民武装警察部队现役警士、义务兵的衔级制度，适用本决定。"

@[legal_source] def srcItem10 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_077", "2022-02-28", ArticleId.body, "18"⟩
  quotation := "十、本决定自2022年3月31日起施行。"

/-! ## 一、适用主体与施行时间边界（导言、第九条、第十条） -/

/-- 本决定适用范围核定所用的人员类别。仅限定于本决定作用域，不替代《预备役人员法》或《军官军衔条例》中的身份定义。 -/
@[legal_model, legal_non_action] inductive PersonnelCategory where
  /-- 中国人民解放军现役士兵。 -/
  | plaActiveSoldier
  /-- 中国人民武装警察部队现役警士（第九条转致适用）。 -/
  | papActiveSergeant
  /-- 中国人民武装警察部队现役义务兵（第九条转致适用）。 -/
  | papActiveConscript
  /-- 本决定直接适用范围外的其他人员（如现役军官、预备役人员、退役士兵等）。 -/
  | outsideDecision
  deriving DecidableEq, Repr

attribute [legal_auxiliary "用于对比本决定未覆盖的外部人员类别，非本决定明列适用主体"]
  PersonnelCategory.outsideDecision

/-- 本决定明列适用的三类现役人员。 -/
@[legal_model] def coveredPersonnel : List PersonnelCategory :=
  [.plaActiveSoldier, .papActiveSergeant, .papActiveConscript]

@[legal_model] def coveredPersonnelModel : LegalModel (List PersonnelCategory) :=
  ⟨{ source := srcPreamble
     supporting := [⟨srcItem9, .relatedProvision, "第九条明确武警部队现役警士、义务兵适用本决定。"⟩]
     methods := [.literal, .systematic]
     conclusion := "本决定直接适用于解放军现役士兵，并依第九条适用于武警部队现役警士与义务兵。"
     scopeNote := "仅界定本决定规范对象的类别，不推定具体人员的现役身份是否已核实。"
     externalFacts := ["相对人是否属于解放军现役士兵或武警现役警士、义务兵。"] },
   coveredPersonnel⟩

@[legal_model] def coveredPersonnelMapping :
    LegalModel.EnumerationMapping coveredPersonnelModel :=
  { entries :=
      [ ("中国人民解放军现役士兵", [.plaActiveSoldier])
      , ("警士", [.papActiveSergeant])
      , ("义务兵", [.papActiveConscript]) ]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第十条规定的施行日期（YYYYMMDD 整数表示：2022 年 3 月 31 日）。 -/
@[legal_model] def effectiveDateYmd : Nat := 20220331

/-- 核定某人员类别在某公历日期是否落入本决定施行后的适用范围；范围外或施行前即否定，无已知否定且有未知时才未定。 -/
@[legal_model] def decisionApplies (category : Option PersonnelCategory) (dateYmd : Option Nat) :
    FactStatus :=
  let subjectOk : FactStatus :=
    match category with
    | some c => FactStatus.ofBool (coveredPersonnel.contains c)
    | none => .undetermined
  let dateOk : FactStatus :=
    match dateYmd with
    | some d => FactStatus.ofBool (decide (effectiveDateYmd ≤ d))
    | none => .undetermined
  subjectOk.and dateOk

@[legal_model] def applicabilityModel :
    LegalModel (Option PersonnelCategory → Option Nat → FactStatus) :=
  ⟨{ source := srcItem10
     supporting :=
       [ ⟨srcPreamble, .relatedProvision, "导言限定本决定规范中国人民解放军现役士兵衔级制度。"⟩
       , ⟨srcItem9, .relatedProvision, "第九条将武警部队现役警士、义务兵纳入本决定适用范围。"⟩ ]
     methods := [.literal, .systematic]
     conclusion := "自 2022 年 3 月 31 日起，解放军现役士兵及武警现役警士、义务兵落入本决定适用范围；施行前及范围外人员不适用，仅在无已知否定且有未知时保留未定。"
     scopeNote := "仅判定主体类别与施行日两个前置维度；过渡衔接办法及军委具体实施细则须另行核查。"
     assumptions := ["日期采用 YYYYMMDD 合法公历整数编码，20220331 表示 2022 年 3 月 31 日。"]
     externalFacts := ["人员现役身份类别及待判断事项发生的实际公历日期。"] },
   decisionApplies⟩

/-- 适用范围成立的充要条件：主体须属三类现役人员之一，且日期已核定不早于 2022-03-31。 -/
theorem decision_applies_iff (cat : Option PersonnelCategory) (day : Option Nat) :
    applicabilityModel.expected cat day = .established ↔
      (∃ c, cat = some c ∧ c ∈ coveredPersonnel) ∧ (∃ d, day = some d ∧ 20220331 ≤ d) := by
  simp only [applicabilityModel, decisionApplies, FactStatus.and_eq_established_iff]
  constructor
  · rintro ⟨hcat, hday⟩
    constructor
    · cases cat with
      | none => cases hcat
      | some c =>
        cases c <;> simp [coveredPersonnel, FactStatus.ofBool] at hcat ⊢
    · cases day with
      | none => cases hday
      | some d =>
        by_cases h : effectiveDateYmd ≤ d
        · exact ⟨d, rfl, h⟩
        · simp [h, FactStatus.ofBool] at hday
  · rintro ⟨⟨c, rfl, hc⟩, ⟨d, rfl, hd⟩⟩
    constructor
    · cases c <;> simp [coveredPersonnel, FactStatus.ofBool] at hc ⊢
    · have h : effectiveDateYmd ≤ d := hd
      simp [h, FactStatus.ofBool]

/-- 施行日临界边界：2022-03-30 尚未施行（否定），2022-03-31 起施行（成立），日期未知保持未定。 -/
theorem decision_applies_date_boundary (c : PersonnelCategory) (hc : c ∈ coveredPersonnel) :
    applicabilityModel.expected (some c) (some 20220330) = .negated ∧
    applicabilityModel.expected (some c) (some 20220331) = .established ∧
    applicabilityModel.expected (some c) none = .undetermined := by
  cases c <;> simp_all [coveredPersonnel, applicabilityModel, decisionApplies,
    effectiveDateYmd, FactStatus.and, FactStatus.ofBool]

/-! ## 二、士兵军衔分类、军士三等七衔与义务兵二衔（第一条第 2 款、第二条、第三条） -/

/-- 第一条第二款明列的士兵军衔两大类别。 -/
@[legal_model, legal_non_action] inductive RankCategory where
  /-- 军士军衔。 -/
  | sergeant
  /-- 义务兵军衔。 -/
  | conscript
  deriving DecidableEq, Repr

@[legal_model] def rankCategories : List RankCategory := [.sergeant, .conscript]

@[legal_model] def rankCategoryModel : LegalModel (List RankCategory) :=
  ⟨{ source := srcItem1p2
     methods := [.literal]
     conclusion := "士兵军衔分为军士军衔与义务兵军衔两大类。"
     scopeNote := "仅表达本决定设定的两类士兵军衔，不含军官或文职人员衔级。" },
   rankCategories⟩

@[legal_model] def rankCategoryMapping :
    LegalModel.EnumerationMapping rankCategoryModel :=
  { entries := [("军士军衔", [.sergeant]), ("义务兵军衔", [.conscript])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第二条明列的军士三等。 -/
@[legal_model, legal_non_action] inductive SergeantGrade where
  /-- 高级军士。 -/
  | senior
  /-- 中级军士。 -/
  | intermediate
  /-- 初级军士。 -/
  | junior
  deriving DecidableEq, Repr

/-- 第二条明列的军士七衔（由高至低）。 -/
@[legal_model, legal_non_action] inductive SergeantRank where
  /-- 一级军士长（最高军衔）。 -/
  | masterSergeant1
  /-- 二级军士长。 -/
  | masterSergeant2
  /-- 三级军士长。 -/
  | masterSergeant3
  /-- 一级上士。 -/
  | staffSergeant1
  /-- 二级上士。 -/
  | staffSergeant2
  /-- 中士。 -/
  | sergeant
  /-- 下士（最低军衔）。 -/
  | corporal
  deriving DecidableEq, Repr

/-- 第二条“三等七衔”的精确等次—衔级配对列表（由高至低）。 -/
@[legal_model] def sergeantHierarchy : List (SergeantGrade × SergeantRank) :=
  [ (.senior, .masterSergeant1)
  , (.senior, .masterSergeant2)
  , (.senior, .masterSergeant3)
  , (.intermediate, .staffSergeant1)
  , (.intermediate, .staffSergeant2)
  , (.junior, .sergeant)
  , (.junior, .corporal) ]

@[legal_model] def sergeantHierarchyModel : LegalModel (List (SergeantGrade × SergeantRank)) :=
  ⟨{ source := srcItem2Lead
     supporting :=
       [ ⟨srcItem2Senior, .relatedProvision, "第（一）项列明高级军士三衔。"⟩
       , ⟨srcItem2Intermediate, .relatedProvision, "第（二）项列明中级军士二衔。"⟩
       , ⟨srcItem2Junior, .relatedProvision, "第（三）项列明初级军士二衔。"⟩
       , ⟨srcItem2Extremes, .relatedProvision, "末句明定一级军士长为最高军衔、下士为最低军衔。"⟩ ]
     methods := [.literal]
     conclusion := "军士军衔分为高级、中级、初级三等，共设一级军士长至下士七衔，依次递减。"
     scopeNote := "仅表示本决定规定的现役军士等次与衔级配置，不涉及 2022 年改革前士官军衔的折算衔接。" },
   sergeantHierarchy⟩

@[legal_model] def sergeantHierarchyMapping :
    LegalModel.EnumerationMapping sergeantHierarchyModel :=
  { entries :=
      [ ("一级军士长", [(.senior, .masterSergeant1)])
      , ("二级军士长", [(.senior, .masterSergeant2)])
      , ("三级军士长", [(.senior, .masterSergeant3)])
      , ("一级上士", [(.intermediate, .staffSergeant1)])
      , ("二级上士", [(.intermediate, .staffSergeant2)])
      , ("中士", [(.junior, .sergeant)])
      , ("下士", [(.junior, .corporal)]) ]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 军士各衔所属等次。 -/
@[legal_model] def sergeantGradeOf : SergeantRank → SergeantGrade
  | .masterSergeant1 | .masterSergeant2 | .masterSergeant3 => .senior
  | .staffSergeant1 | .staffSergeant2 => .intermediate
  | .sergeant | .corporal => .junior

/-- 军士三等的序数编码（初级 = 0，中级 = 1，高级 = 2）。 -/
@[legal_model] def sergeantGradeOrder : SergeantGrade → Nat
  | .junior => 0
  | .intermediate => 1
  | .senior => 2

/-- 军士七衔的序数编码（下士 = 0，中士 = 1，…，一级军士长 = 6），数值越大军衔越高。 -/
@[legal_model] def sergeantOrder : SergeantRank → Nat
  | .corporal => 0
  | .sergeant => 1
  | .staffSergeant2 => 2
  | .staffSergeant1 => 3
  | .masterSergeant3 => 4
  | .masterSergeant2 => 5
  | .masterSergeant1 => 6

@[legal_model] def sergeantOrderingModel :
    LegalModel (SergeantRank → SergeantGrade × Nat × Nat) :=
  ⟨{ source := srcItem2Extremes
     supporting :=
       [ ⟨srcItem2Lead, .relatedProvision, "第二条导句确立三等七衔结构。"⟩
       , ⟨srcItem2Senior, .relatedProvision, "高级军士由高至低为一级、二级、三级军士长。"⟩
       , ⟨srcItem2Intermediate, .relatedProvision, "中级军士由高至低为一级、二级上士。"⟩
       , ⟨srcItem2Junior, .relatedProvision, "初级军士由高至低为中士、下士。"⟩ ]
     methods := [.literal]
     conclusion := "军士七衔严格全序，一级军士长最高、下士最低，且高一等次的所有衔级均高于低一等次的衔级。"
     scopeNote := "序数编码仅用于军士七衔内部高低比较，不直接与军官军衔或跨法衔级做数值加减。" },
   fun r => (sergeantGradeOf r, sergeantGradeOrder (sergeantGradeOf r), sergeantOrder r)⟩

/-- 第二条极值与结构定理：军士共设七衔，一级军士长为唯一最高军衔，下士为唯一最低军衔。 -/
theorem sergeant_extremes :
    sergeantHierarchyModel.expected.length = 7 ∧
    (∀ r : SergeantRank, r ≠ .masterSergeant1 → sergeantOrder r < sergeantOrder .masterSergeant1) ∧
    (∀ r : SergeantRank, r ≠ .corporal → sergeantOrder .corporal < sergeantOrder r) := by
  refine ⟨by decide, ?_, ?_⟩
  · intro r hr
    cases r <;> first | exact absurd rfl hr | decide
  · intro r hr
    cases r <;> first | exact absurd rfl hr | decide

/-- 等次单调性定理：所属军士等次严格更高的衔级，其军士衔级必然严格更高。 -/
theorem sergeant_grade_monotone (a b : SergeantRank)
    (h : sergeantGradeOrder (sergeantGradeOf b) < sergeantGradeOrder (sergeantGradeOf a)) :
    sergeantOrder b < sergeantOrder a := by
  cases a <;> cases b <;> simp_all [sergeantGradeOf, sergeantGradeOrder, sergeantOrder]

/-- 第三条明列的义务兵二衔（由高至低）。 -/
@[legal_model, legal_non_action] inductive ConscriptRank where
  /-- 上等兵。 -/
  | privateFirstClass
  /-- 列兵。 -/
  | private_
  deriving DecidableEq, Repr

@[legal_model] def conscriptRanks : List ConscriptRank := [.privateFirstClass, .private_]

@[legal_model] def conscriptRankModel : LegalModel (List ConscriptRank) :=
  ⟨{ source := srcItem3
     methods := [.literal]
     conclusion := "义务兵军衔由高至低分为上等兵、列兵两衔。"
     scopeNote := "仅表达本决定规定的义务兵军衔等级。" },
   conscriptRanks⟩

@[legal_model] def conscriptRankMapping :
    LegalModel.EnumerationMapping conscriptRankModel :=
  { entries := [("上等兵", [.privateFirstClass]), ("列兵", [.private_])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 义务兵二衔的序数编码（列兵 = 0，上等兵 = 1）。 -/
@[legal_model] def conscriptOrder : ConscriptRank → Nat
  | .private_ => 0
  | .privateFirstClass => 1

@[legal_model] def conscriptOrderingModel : LegalModel (ConscriptRank → Nat) :=
  ⟨{ source := srcItem3
     methods := [.literal]
     conclusion := "义务兵军衔中上等兵严格高于列兵。"
     scopeNote := "仅用于义务兵二衔内部高低比较。" },
   conscriptOrder⟩

/-- 第三条序次定理：上等兵严格高于列兵。 -/
theorem conscript_order_strict :
    conscriptOrderingModel.expected .private_ <
      conscriptOrderingModel.expected .privateFirstClass := by
  decide

/-! ## 三、跨类别军衔比较与多解释对照（第二、三、八条 — 反隐藏冲突铁律） -/

/-- 现役士兵的全部九个具体军衔（军士七衔与义务兵二衔的直和）。 -/
@[legal_model, legal_non_action] inductive SoldierRank where
  | sergeant (rank : SergeantRank)
  | conscript (rank : ConscriptRank)
  deriving DecidableEq, Repr

/-- 九个具体士兵军衔的完整列表。 -/
@[legal_model] def allSoldierRanks : List SoldierRank :=
  [ .sergeant .masterSergeant1
  , .sergeant .masterSergeant2
  , .sergeant .masterSergeant3
  , .sergeant .staffSergeant1
  , .sergeant .staffSergeant2
  , .sergeant .sergeant
  , .sergeant .corporal
  , .conscript .privateFirstClass
  , .conscript .private_ ]

@[legal_model] def allSoldierRanksModel : LegalModel (List SoldierRank) :=
  ⟨{ source := srcItem1p2
     supporting :=
       [ ⟨srcItem2Senior, .relatedProvision, "高级军士三衔。"⟩
       , ⟨srcItem2Intermediate, .relatedProvision, "中级军士二衔。"⟩
       , ⟨srcItem2Junior, .relatedProvision, "初级军士二衔。"⟩
       , ⟨srcItem3, .relatedProvision, "义务兵二衔。"⟩ ]
     methods := [.literal, .systematic]
     conclusion := "士兵军衔由军士七衔与义务兵二衔构成，共九个具体衔级。"
     scopeNote := "列举全部九个衔级；军士与义务兵之间的跨类高低排序另见下方双解释分支。" },
   allSoldierRanks⟩

@[legal_model] def allSoldierRanksMapping :
    LegalModel.EnumerationMapping allSoldierRanksModel :=
  { entries :=
      [ ("一级军士长", [.sergeant .masterSergeant1])
      , ("二级军士长", [.sergeant .masterSergeant2])
      , ("三级军士长", [.sergeant .masterSergeant3])
      , ("一级上士", [.sergeant .staffSergeant1])
      , ("二级上士", [.sergeant .staffSergeant2])
      , ("中士", [.sergeant .sergeant])
      , ("下士", [.sergeant .corporal])
      , ("上等兵", [.conscript .privateFirstClass])
      , ("列兵", [.conscript .private_]) ]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 分支 A（纯决定文义读法）：仅在军士内部或义务兵内部比较高低；跨类比较因本决定正文未明文载明而返回 `none`（未定）。 -/
@[legal_model] def compareRankLiteral : SoldierRank → SoldierRank → Option Ordering
  | .sergeant a, .sergeant b => some (compare (sergeantOrder a) (sergeantOrder b))
  | .conscript a, .conscript b => some (compare (conscriptOrder a) (conscriptOrder b))
  | .sergeant _, .conscript _ => none
  | .conscript _, .sergeant _ => none

@[legal_model] def compareRankLiteralModel :
    LegalModel (SoldierRank → SoldierRank → Option Ordering) :=
  ⟨{ source := srcItem2Extremes
     supporting :=
       [ ⟨srcItem3, .relatedProvision, "第三条仅在义务兵内部规定上等兵高于列兵。"⟩
       , ⟨srcItem8, .relatedProvision, "第八条将具体管理制度授权中央军事委员会规定。"⟩ ]
     methods := [.literal]
     conclusion := "严格按本决定字面文本，仅可推导出军士七衔内部及义务兵二衔内部的全序，军士与义务兵之间的跨类高低关系须结合中央军委配套规定核定。"
     scopeNote := "此分支不否定军队实践中军士高于义务兵的制度常态，仅诚实暴露本决定单行文本未明文载明跨类衔接句的规范边界。" },
   compareRankLiteral⟩

/-- 分支 B（体系解释九衔全序读法）：将全部七级军士军衔置于两级义务兵军衔之上（下士 > 上等兵 > 列兵）。 -/
@[legal_model] def unifiedRankLevel : SoldierRank → Nat
  | .conscript r => conscriptOrder r
  | .sergeant r => sergeantOrder r + 2

@[legal_model] def compareRankUnified (a b : SoldierRank) : Option Ordering :=
  some (compare (unifiedRankLevel a) (unifiedRankLevel b))

@[legal_model] def compareRankUnifiedModel :
    LegalModel (SoldierRank → SoldierRank → Option Ordering) :=
  ⟨{ source := srcItem1p2
     supporting :=
       [ ⟨srcItem2Extremes, .relatedProvision, "第二条确立军士七衔序次。"⟩
       , ⟨srcItem3, .relatedProvision, "第三条确立义务兵二衔序次。"⟩
       , ⟨srcItem8, .relatedProvision, "第八条授权中央军事委员会规定现役士兵衔级管理制度。"⟩ ]
     methods := [.systematic, .purposive]
     conclusion := "结合军衔体系结构与军队现役士兵管理惯例，军士军衔整体高于义务兵军衔，形成一级军士长至列兵的九衔全序。"
     scopeNote := "属于开放体系解释分支，是否由中央军委配套规范明文确认须结合现行有效军委法规核复。"
     assumptions := ["假设现行中央军委配套规定及共同条令确立全部军士军衔高于义务兵军衔。"] },
   compareRankUnified⟩

/-- 候选解释分支 A（纯决定字面文本）：判定甲军衔严格高于乙的命题。 -/
@[legal_auxiliary "用于多解释框架中对照分支 A 与分支 B 在跨类比较上的分歧"]
def literalHigherCandidate : Candidate (SoldierRank × SoldierRank) :=
  { id := "cn_04_077_literal_within_category"
    provisionId := "cn_04_077#body"
    methods := [.literal]
    basis :=
      { kind := .doctrinalOpinion
        sourceTitle := "《关于中国人民解放军现役士兵衔级制度的决定》第二条、第三条文义边界"
        effectiveDate := some 20220331
        scopeNote := "仅依本决定正文，不引入未核验的军委下位配套规范。" }
    status := .admissibleOpen
    applies := fun _ => True
    holds := fun p => compareRankLiteralModel.expected p.1 p.2 = some .gt }

/-- 候选解释分支 B（体系九衔全序）：判定甲军衔严格高于乙的命题。 -/
@[legal_auxiliary "用于多解释框架中对照分支 A 与分支 B 在跨类比较上的分歧"]
def unifiedHigherCandidate : Candidate (SoldierRank × SoldierRank) :=
  { id := "cn_04_077_systematic_nine_rank"
    provisionId := "cn_04_077#body"
    methods := [.systematic, .purposive]
    basis :=
      { kind := .doctrinalOpinion
        sourceTitle := "军士军衔高于义务兵军衔的体系解释（待核对中央军委配套规定原文）"
        effectiveDate := some 20220331
        scopeNote := "将七级军士置于两级义务兵之上，构成九衔全序。" }
    status := .admissibleOpen
    applies := fun _ => True
    holds := fun p => compareRankUnifiedModel.expected p.1 p.2 = some .gt }

/-- 同类一致定理：在同为军士或同为义务兵时，纯文义分支与九衔体系分支完全一致。 -/
theorem rank_comparison_agrees_within_category :
    (∀ a b : SergeantRank,
      compareRankLiteralModel.expected (.sergeant a) (.sergeant b) =
        compareRankUnifiedModel.expected (.sergeant a) (.sergeant b)) ∧
    (∀ a b : ConscriptRank,
      compareRankLiteralModel.expected (.conscript a) (.conscript b) =
        compareRankUnifiedModel.expected (.conscript a) (.conscript b)) := by
  constructor
  · intro a b
    cases a <;> cases b <;> decide
  · intro a b
    cases a <;> cases b <;> decide

/-- 跨类解释分歧定理（反隐藏冲突）：对“下士 vs 上等兵”，两分支的差异在于能否确证下士严格高于上等兵。文义分支未定，不推得下士较低。 -/
theorem cross_category_comparison_disagreement :
    DisagreeOn (fun _ : SoldierRank × SoldierRank => True)
      (fun p => compareRankLiteralModel.expected p.1 p.2 = some .gt)
      (fun p => compareRankUnifiedModel.expected p.1 p.2 = some .gt) := by
  refine ⟨(.sergeant .corporal, .conscript .privateFirstClass), trivial, Or.inr ?_⟩
  constructor <;> decide

/-! ## 四、上下级判定与职务隶属例外（第五条） -/

/-- 两名士兵之间的职务隶属关系（第五条第二句的事实输入域，非明列清单）。 -/
@[legal_auxiliary "用于表达两名士兵间职务隶属关系及未核定状态的技术输入域，非本条明列清单"]
inductive DutySubordination where
  /-- 甲在职务上隶属于乙（乙职务高）。 -/
  | aSubordinateToB
  /-- 乙在职务上隶属于甲（甲职务高）。 -/
  | bSubordinateToA
  /-- 已核定双方不存在职务隶属关系。 -/
  | noSubordination
  /-- 双方职务隶属关系尚未核定。 -/
  | undetermined
  deriving DecidableEq, Repr

/-- 交换甲乙角色时的职务隶属关系变换。 -/
@[legal_auxiliary "交换比较双方位置时的职务隶属关系对称变换"]
def DutySubordination.swap : DutySubordination → DutySubordination
  | .aSubordinateToB => .bSubordinateToA
  | .bSubordinateToA => .aSubordinateToB
  | .noSubordination => .noSubordination
  | .undetermined => .undetermined

/-- 第五条上下级判定结果的技术输出域（非明列清单）。 -/
@[legal_auxiliary "用于表达第五条上下级判定结论及未定状态的技术输出域，非明列清单"]
inductive SuperiorOutcome where
  /-- 甲为上级。 -/
  | aSuperior
  /-- 乙为上级。 -/
  | bSuperior
  /-- 无法依本条确定（含单读第五项时同衔、跨类未定或职务隶属关系未核定）。 -/
  | undetermined
  deriving DecidableEq, Repr

/-- 交换甲乙角色时的上下级结果变换。 -/
@[legal_auxiliary "交换比较双方位置时的上下级结果对称变换"]
def SuperiorOutcome.swap : SuperiorOutcome → SuperiorOutcome
  | .aSuperior => .bSuperior
  | .bSuperior => .aSuperior
  | .undetermined => .undetermined

/-- 第五条核心规则：军衔不等时原则上军衔高者为上级；军衔高者在职务上隶属于军衔低者时，职务高者为上级；
职务隶属未核定、军衔相等或军衔比较未定时，均保持 `undetermined`。 -/
@[legal_model] def determineSuperior (rankCmp : Option Ordering) (sub : DutySubordination) :
    SuperiorOutcome :=
  match rankCmp, sub with
  | some .gt, .aSubordinateToB => .bSuperior
  | some .gt, .noSubordination => .aSuperior
  | some .gt, .bSubordinateToA => .aSuperior
  | some .gt, .undetermined => .undetermined
  | some .lt, .bSubordinateToA => .aSuperior
  | some .lt, .noSubordination => .bSuperior
  | some .lt, .aSubordinateToB => .bSuperior
  | some .lt, .undetermined => .undetermined
  | some .eq, _ => .undetermined
  | none, _ => .undetermined

@[legal_model] def superiorityModel :
    LegalModel (Option Ordering → DutySubordination → SuperiorOutcome) :=
  ⟨{ source := srcItem5
     methods := [.literal]
     conclusion := "军衔高低不同时，原则上军衔高者为上级；但军衔高者在职务上隶属于军衔低者时，职务高者为上级。第五条未规定同衔士兵间的上下级规则，亦不得在职务隶属关系未核定时默认推定。"
     scopeNote := "仅建模本决定第五条直接文义；同衔未定仅限单读本项，未纳入自 2025-04-01 起施行的《中国人民解放军内务条令》第三十二条。"
     externalFacts := ["两名士兵的军衔高低比较结果，以及是否存在职务上的隶属关系。"] },
   determineSuperior⟩

/-- 角色对称定理：互换甲乙两名士兵，上下级判定结果严格对调。 -/
theorem superior_swap (cmp : Option Ordering) (sub : DutySubordination) :
    superiorityModel.expected (cmp.map Ordering.swap) sub.swap =
      (superiorityModel.expected cmp sub).swap := by
  cases cmp with
  | none => cases sub <;> rfl
  | some o => cases o <;> cases sub <;> rfl

/-- 职务隶属翻转定理：军衔高者在无隶属时为上级，一旦在职务上隶属于军衔低者，上下级关系严格翻转。 -/
theorem duty_subordination_overrides_higher_rank :
    (superiorityModel.expected (some .gt) .noSubordination = .aSuperior ∧
     superiorityModel.expected (some .gt) .aSubordinateToB = .bSuperior) ∧
    (superiorityModel.expected (some .lt) .noSubordination = .bSuperior ∧
     superiorityModel.expected (some .lt) .bSubordinateToA = .aSuperior) := by
  decide

/-- 防御性未定定理：无论军衔高低如何，只要职务隶属关系尚未核定，均不得推定任一方为上级。 -/
theorem superior_requires_known_subordination (cmp : Option Ordering) :
    superiorityModel.expected cmp .undetermined = .undetermined := by
  cases cmp with
  | none => rfl
  | some o => cases o <;> rfl

/-- 仅就《决定》第五项而言，正文仅针对“军衔高的士兵与军衔低的士兵”，同衔情形下对任意职务隶属输入均返回未定。 -/
theorem equal_rank_unspecified (sub : DutySubordination) :
    superiorityModel.expected (some .eq) sub = .undetermined := by
  cases sub <;> rfl

/-! ## 五、军衔变动动作与授予、晋升依据（第六条、第八条） -/

/-- 本决定第六条、第八条涉及的四类军衔管理动作。 -/
@[legal_model, legal_action] inductive RankAction where
  /-- 授予。 -/
  | confer
  /-- 晋升。 -/
  | promote
  /-- 降级。 -/
  | demote
  /-- 剥夺。 -/
  | deprive
  deriving DecidableEq, Repr

/-- 第六条明列受三项依据约束的动作：授予、晋升。 -/
@[legal_model] def item6RankActions : List RankAction := [.confer, .promote]

@[legal_model] def item6RankActionsModel : LegalModel (List RankAction) :=
  ⟨{ source := srcItem6
     methods := [.literal]
     conclusion := "第六条的考量依据适用于士兵军衔的授予与晋升两类动作。"
     scopeNote := "降级与剥夺由第八条另行交由中央军事委员会规定，不在第六条字面动作清单内。" },
   item6RankActions⟩

@[legal_model] def item6RankActionsMapping :
    LegalModel.EnumerationMapping item6RankActionsModel :=
  { entries := [("授予", [.confer]), ("晋升", [.promote])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第八条明列由中央军事委员会规定管理制度的四类军衔动作。 -/
@[legal_model] def item8RankActions : List RankAction := [.confer, .promote, .demote, .deprive]

@[legal_model] def item8RankActionsModel : LegalModel (List RankAction) :=
  ⟨{ source := srcItem8
     methods := [.literal]
     conclusion := "第八条列明军衔授予、晋升、降级、剥夺等管理制度由中央军事委员会规定。"
     scopeNote := "第八条含“等管理制度”开放表述，四项动作不构成对中央军委管理权限的穷尽限制。" },
   item8RankActions⟩

@[legal_model] def item8RankActionsMapping :
    LegalModel.EnumerationMapping item8RankActionsModel :=
  { entries :=
      [ ("授予", [.confer])
      , ("晋升", [.promote])
      , ("降级", [.demote])
      , ("剥夺", [.deprive]) ]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 共享动作词汇表在本专题的唯一法源绑定适配器。 -/
@[legal_model] def rankActionVocabularyAdapter :
    LegalModel (RankAction → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  ⟨{ source := srcItem8
     supporting := [⟨srcItem6, .relatedProvision, "第六条规定军衔授予、晋升的依据。"⟩]
     methods := [.literal]
     conclusion := "将本决定第六条、第八条的军衔授予、晋升、降级、剥夺映射为跨专题抽象行为概念。"
     scopeNote := "仅提供动作词义成分，不赋予具体批准权限；具体审批主体与条件依第八条由中央军委规定。" },
   fun
     | .confer => [.award]
     | .promote => [.decide]
     | .demote => [.change]
     | .deprive => [.revoke]⟩

/-- 第六条明列的军衔授予、晋升三项法定依据。 -/
@[legal_model, legal_non_action] inductive GrantPromotionBasis where
  /-- 本人任职岗位。 -/
  | post
  /-- 德才表现。 -/
  | integrityAndAbility
  /-- 服役贡献。 -/
  | serviceContribution
  deriving DecidableEq, Repr

@[legal_model] def grantPromotionBases : List GrantPromotionBasis :=
  [.post, .integrityAndAbility, .serviceContribution]

@[legal_model] def grantPromotionBasesModel : LegalModel (List GrantPromotionBasis) :=
  ⟨{ source := srcItem6
     methods := [.literal]
     conclusion := "士兵军衔的授予与晋升须以本人任职岗位、德才表现和服役贡献三项作为依据。"
     scopeNote := "本条仅列出考量维度，具体量化标准、年限与审批程序依第八条由中央军委另定。" },
   grantPromotionBases⟩

@[legal_model] def grantPromotionBasesMapping :
    LegalModel.EnumerationMapping grantPromotionBasesModel :=
  { entries :=
      [ ("任职岗位", [.post])
      , ("德才表现", [.integrityAndAbility])
      , ("服役贡献", [.serviceContribution]) ]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 核验军衔授予或晋升的三项法定依据是否均已核实具备；任一项否定则整体否定，无否定且有未知才未定。 -/
@[legal_model] def grantPromotionBasesSatisfied
    (post integrity contribution : FactStatus) : FactStatus :=
  post.and (integrity.and contribution)

@[legal_model] def grantPromotionBasesCheckModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcItem6
     methods := [.literal]
     conclusion := "三项依据为并列考量要素，须全部核实具备方能确认依据齐备；任一项缺失即不满足，无否定且有未知才未定。"
     scopeNote := "仅刻画三项法定依据的完备性检查，不替代中央军委规定的衔级年限、考核与任用等实质条件。"
     externalFacts := ["本人任职岗位、德才表现与服役贡献三项实质考核结论。"] },
   grantPromotionBasesSatisfied⟩

/-- 第六条三项依据完备性充要定理。 -/
theorem grant_promotion_bases_iff (p i c : FactStatus) :
    grantPromotionBasesCheckModel.expected p i c = .established ↔
      p = .established ∧ i = .established ∧ c = .established := by
  simp [grantPromotionBasesCheckModel, grantPromotionBasesSatisfied,
    FactStatus.and_eq_established_iff]

/-! ## 六、军种冠名、标志佩带义务与中央军委授权保留事项（第四、七、八条） -/

/-- 冠名空白限定为空格、制表、回车、换行和全角空格 U+3000。 -/
@[legal_model] def isTitleWhitespace (c : Char) : Bool :=
  c.isWhitespace || c == '　'

/-- 第四条：任一名称为空或仅含上述空白时返回 none，否则原样拼接。 -/
@[legal_model] def prefixServiceBranch (serviceName rankTitle : String) : Option String :=
  if serviceName.toList.all isTitleWhitespace || rankTitle.toList.all isTitleWhitespace then
    none
  else
    some (serviceName ++ rankTitle)

@[legal_model] def serviceBranchPrefixModel : LegalModel (String → String → Option String) :=
  ⟨{ source := srcItem4
     methods := [.literal]
     conclusion := "士兵军衔按军种划分种类，完整军衔称谓在军衔名称前冠以军种名称。"
     scopeNote := "仅校验两名称均含非空白字符；具体军种名称清单及武警部队冠名方式须另依军委及武警配套规定核定。"
     externalFacts := ["士兵所属军种的法定简称及所授具体军衔名称。"] },
   prefixServiceBranch⟩

/-- 第四条：两名称均含非空白字符当且仅当返回原样拼接的称谓。 -/
theorem service_branch_prefix_iff (s r : String) :
    serviceBranchPrefixModel.expected s r = some (s ++ r) ↔
      s.toList.all isTitleWhitespace = false ∧ r.toList.all isTitleWhitespace = false := by
  unfold serviceBranchPrefixModel prefixServiceBranch
  simp only [Bool.or_eq_true]
  by_cases hs : s.toList.all isTitleWhitespace = true <;>
    by_cases hr : r.toList.all isTitleWhitespace = true <;>
    simp [hs, hr]

/-- 第四条：恰在至少一个名称为空或全为空白时拒绝冠名。 -/
theorem service_branch_prefix_none_iff (s r : String) :
    serviceBranchPrefixModel.expected s r = none ↔
      s.toList.all isTitleWhitespace = true ∨ r.toList.all isTitleWhitespace = true := by
  unfold serviceBranchPrefixModel prefixServiceBranch
  simp only [Bool.or_eq_true]
  split <;> simp_all

/-- 第七条第二款：仅核验“适用且佩带符合规定”的合取，否定本身不证明违规。 -/
@[legal_model] def insigniaWearingCompliant
    (inScope matchesRank followsRules : FactStatus) : FactStatus :=
  inScope.and (matchesRank.and followsRules)

@[legal_model] def insigniaWearingModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcItem7p2
     supporting := [⟨srcItem7p1, .relatedProvision, "第七条第一款明确标志式样和佩带办法由中央军委规定。"⟩]
     methods := [.literal, .systematic]
     conclusion := "士兵佩带军衔标志须同时满足属于本决定适用人员、所佩标志与本人军衔相符、且符合中央军委佩带办法三项条件。"
     scopeNote := "任一项否定即否定合取，无否定且有未知才未定。认定违反佩带义务须先确认适用，再确认标志不符或佩带方式不合规定。"
     externalFacts := ["是否属适用人员、所佩标志是否与本人现役军衔相符、是否符合军委佩带办法。"] },
   insigniaWearingCompliant⟩

/-- 第七条第二款适用且合规的充要条件，标志不符足以否定合取。 -/
theorem insignia_wearing_compliant_iff (inScope matchesRank followsRules : FactStatus) :
    (insigniaWearingModel.expected inScope matchesRank followsRules = .established ↔
      inScope = .established ∧ matchesRank = .established ∧ followsRules = .established) ∧
    (matchesRank = .negated →
      insigniaWearingModel.expected inScope matchesRank followsRules = .negated) := by
  constructor
  · simp [insigniaWearingModel, insigniaWearingCompliant, FactStatus.and_eq_established_iff]
  · intro h
    cases inScope <;> cases followsRules <;>
      simp [insigniaWearingModel, insigniaWearingCompliant, h, FactStatus.and]

/-- 第七条第一款、第八条明列交由中央军事委员会规定的非动作类制度事项（军衔四类动作另见 `RankAction`）。 -/
@[legal_model, legal_non_action] inductive CmcDelegatedMatter where
  /-- 士兵军衔的标志式样（第七条第一款）。 -/
  | insigniaDesign
  /-- 士兵军衔标志的佩带办法（第七条第一款）。 -/
  | wearingRules
  /-- 士兵服现役的衔级年限（第八条）。 -/
  | rankTenure
  /-- 培训管理制度（第八条）。 -/
  | training
  /-- 考核管理制度（第八条）。 -/
  | assessment
  /-- 任用管理制度（第八条）。 -/
  | appointment
  deriving DecidableEq, Repr

@[legal_model] def cmcItem7Matters : List CmcDelegatedMatter :=
  [.insigniaDesign, .wearingRules]

@[legal_model] def cmcItem7MattersModel : LegalModel (List CmcDelegatedMatter) :=
  ⟨{ source := srcItem7p1
     methods := [.literal]
     conclusion := "士兵军衔的标志式样和佩带办法由中央军事委员会规定。"
     scopeNote := "仅记录第七条第一款明列的两项军委制定事项。" },
   cmcItem7Matters⟩

@[legal_model] def cmcItem7MattersMapping :
    LegalModel.EnumerationMapping cmcItem7MattersModel :=
  { entries := [("标志式样", [.insigniaDesign]), ("佩带办法", [.wearingRules])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def cmcItem8Matters : List CmcDelegatedMatter :=
  [.rankTenure, .training, .assessment, .appointment]

@[legal_model] def cmcItem8MattersModel : LegalModel (List CmcDelegatedMatter) :=
  ⟨{ source := srcItem8
     methods := [.literal]
     conclusion := "士兵服现役的衔级年限以及培训、考核、任用等管理制度由中央军事委员会规定。"
     scopeNote := "第八条以“等管理制度”作开放列举；未列入本清单的事项不当然排除中央军委的制定权。" },
   cmcItem8Matters⟩

@[legal_model] def cmcItem8MattersMapping :
    LegalModel.EnumerationMapping cmcItem8MattersModel :=
  { entries :=
      [ ("服现役的衔级年限", [.rankTenure])
      , ("培训", [.training])
      , ("考核", [.assessment])
      , ("任用", [.appointment]) ]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-! ## 七、临界边界与正反例匿名回归 -/

-- 施行日与主体边界：2022-03-30 尚未施行，2022-03-31 起武警现役警士适用，范围外人员不适用，已施行但主体未知时未定。
example :
    applicabilityModel.expected (some .plaActiveSoldier) (some 20220330) = .negated ∧
    applicabilityModel.expected (some .papActiveSergeant) (some 20220331) = .established ∧
    applicabilityModel.expected (some .outsideDecision) (some 20220331) = .negated ∧
    applicabilityModel.expected none (some 20220330) = .negated ∧
    applicabilityModel.expected (some .outsideDecision) none = .negated ∧
    applicabilityModel.expected none (some 20220331) = .undetermined := by
  decide

-- 跨类比较双分支对照：下士 vs 上等兵在纯文义分支为 none，在九衔体系分支为 some .gt。
example :
    compareRankLiteralModel.expected (.sergeant .corporal) (.conscript .privateFirstClass) = none ∧
    compareRankUnifiedModel.expected (.sergeant .corporal) (.conscript .privateFirstClass) = some .gt := by
  decide

-- 第五条上下级判定与职务隶属翻转：无隶属时军衔高者为上级；军衔高者职务隶属于军衔低者时翻转；同衔或隶属未知均未定。
example :
    let cmp := compareRankUnifiedModel.expected (.sergeant .masterSergeant1) (.conscript .private_)
    superiorityModel.expected cmp .noSubordination = .aSuperior ∧
    superiorityModel.expected cmp .aSubordinateToB = .bSuperior ∧
    superiorityModel.expected cmp .undetermined = .undetermined ∧
    superiorityModel.expected (some .eq) .aSubordinateToB = .undetermined := by
  decide

-- 第四条军种冠名正反例。
example :
    serviceBranchPrefixModel.expected "海军" "一级军士长" = some "海军一级军士长" ∧
    serviceBranchPrefixModel.expected "" "一级军士长" = none ∧
    serviceBranchPrefixModel.expected "　" "中士" = none ∧
    serviceBranchPrefixModel.expected "陆军" "　" = none ∧
    serviceBranchPrefixModel.expected "陆军" "   " = none := by
  decide

-- 第六条、第七条第二款三值逻辑边界：缺失任一要件则否定，无否定且有未知才未定。
example :
    grantPromotionBasesCheckModel.expected .established .established .established = .established ∧
    grantPromotionBasesCheckModel.expected .established .undetermined .established = .undetermined ∧
    grantPromotionBasesCheckModel.expected .established .negated .undetermined = .negated ∧
    insigniaWearingModel.expected .negated .established .established = .negated ∧
    insigniaWearingModel.expected .undetermined .negated .established = .negated ∧
    insigniaWearingModel.expected .established .negated .established = .negated ∧
    insigniaWearingModel.expected .established .established .undetermined = .undetermined := by
  decide

end CnLaw.Semantics.Administrative.SoldierRank
