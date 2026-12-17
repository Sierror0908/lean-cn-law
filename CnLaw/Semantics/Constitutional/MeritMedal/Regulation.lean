import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TemporalValidity
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 全国人大常委会批准决定（`cn_02_013`）及《关于授予军队离休干部中国人民解放军功勋荣誉章的规定》

## 法源与版本
1. **全国人大常委会批准决定**（`cn_02_013`）：《全国人民代表大会常务委员会关于批准中央军事委员会〈关于授予军队离休干部中国人民解放军功勋荣誉章的规定〉的决定》，1988年7月1日第七届全国人民代表大会常务委员会第二次会议通过并生效。
2. **被批准的中央军委规定**：《中华人民共和国中央军事委员会关于授予军队离休干部中国人民解放军功勋荣誉章的规定》，1988年7月1日第七届全国人民代表大会常务委员会第二次会议批准，依第十四条自公布之日起施行。官方全文核对来源：`https://www.12371.cn/2021/02/01/ARTI1612170656082700.shtml`（共产党员网，标注来源：中国人大网）。

## 阅读导航
- **一、批准决定权责分工**（决定正文）：全国人大常委会决定批准，中央军事委员会公布施行。
- **二、章种分类与入伍/参加革命工作时间窗**（第一条、第二至五条）：红星功勋荣誉章（分两级）、独立功勋荣誉章、胜利功勋荣誉章，及三段严密衔接的公历闭区间边界。
- **三、红星章分级与字面重叠冲突**（第二条、第三条）：显性对比字面匹配与体系降级/高阶优先规则，证成两处字面重叠（降级例外重叠与“未授衔/大校以下但曾任省部级以上”重叠）。
- **四、授予资格、暂缓、排除与第十二条延伸范围**（第二至七条、第十二条）：完整可执行资格判定函数，保留三值未知状态。
- **五、军内优待、判刑后剥夺决定与禁止行为及遗失补发边界**（第九至十一条）：区分“触犯刑律被判刑”触发中央军委裁量与“实际被剥夺”终止优待，保留证书遗失能否补发的规范空白。

## 共用口径与模型边界
- 日期采用经校验的 `YYYYMMDD` 整数公历日（`CnLaw.DatedReference.Day`）；“以前”“以后”与“至……期间”按相邻自然日严密衔接的文义与体系解释为闭区间端点。
- 入伍或参加革命工作日期由外部核定，事实状态字段采用 `CnLaw.Organization.FactStatus` 三值状态，未核实事实不塌缩为否定。
- 本模型不自行断言 1988 年《规定》此后是否被修改、替代或废止，亦不替代中央军委及原总政治部实施办法的个案认定。
-/

namespace CnLaw.Semantics.MeritMedal

open CnLaw CnLaw.Organization CnLaw.DatedReference
open CnLaw.Semantics.Shared.ActionVocabulary

/-! ## 一、批准决定权责分工（`cn_02_013` 正文） -/

@[legal_source] def approvalDecisionSource : LawSource.SourceText where
  provision := ⟨.registered "cn_02_013", "1988-07-01", ArticleId.body, "body"⟩
  quotation := "第七届全国人民代表大会常务委员会第二次会议决定：批准中央军事委员会《关于授予军队离休干部中国人民解放军功勋荣誉章的规定》，由中央军事委员会公布施行。"

/-- 批准决定正文涉及的两类国家机关主体。 -/
@[legal_model, legal_non_action] inductive DecisionOrgan where
  | npcsc  -- 第七届全国人民代表大会常务委员会（第二次会议）
  | cmc    -- 中央军事委员会
  deriving DecidableEq, Repr

/-- 批准决定正文列明的三项机关行为：决定批准、公布、施行。 -/
@[legal_model, legal_action] inductive ApprovalAction where
  | decideApprove  -- 决定：批准
  | promulgate     -- 公布
  | implement      -- 施行
  deriving DecidableEq, Repr

/-- 决定正文的机关与行为配对清单：全国人大常委会决定批准，中央军委公布、施行。 -/
@[legal_model] def approvalSteps : List (DecisionOrgan × ApprovalAction) :=
  [(.npcsc, .decideApprove), (.cmc, .promulgate), (.cmc, .implement)]

@[legal_model] def approvalStepsModel : LegalModel (List (DecisionOrgan × ApprovalAction)) :=
  ⟨{ source := approvalDecisionSource
     methods := [.literal]
     conclusion := "第七届全国人大常委会第二次会议决定批准该规定，并明确由中央军委负责公布与施行。"
     scopeNote := "仅刻画批准决定本身的机关分工，不判断实际公布日期或后续修废状态。" },
   approvalSteps⟩

@[legal_model] def approvalStepsMapping : LegalModel.EnumerationMapping approvalStepsModel :=
  { entries :=
      [("全国人民代表大会常务委员会第二次会议决定：批准", [(.npcsc, .decideApprove)]),
       ("中央军事委员会公布", [(.cmc, .promulgate)]),
       ("施行", [(.cmc, .implement)])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 批准决定行为到跨专题共享动作概念的适配：“决定：批准”保留决定与批准两项成分。 -/
@[legal_model] def approvalActionAdapter :
    LegalModel (ApprovalAction → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  ⟨{ source := approvalDecisionSource
     methods := [.literal]
     conclusion := "决定批准对应决定与批准两项动作，公布对应发布，施行对应施行。"
     scopeNote := "仅作本决定语境下的词义适配，不扩展任何机关职权。" },
   fun
     | .decideApprove => [.decide, .approve]
     | .promulgate => [.publish]
     | .implement => [.implement]⟩

/-- 批准决定区分批准机关与公布施行机关：全国人大常委会仅列明决定批准，公布与施行归中央军委。 -/
theorem approval_organ_separation :
    (.npcsc, .decideApprove) ∈ approvalStepsModel.expected ∧
    (.cmc, .promulgate) ∈ approvalStepsModel.expected ∧
    (.cmc, .implement) ∈ approvalStepsModel.expected ∧
    (.npcsc, .promulgate) ∉ approvalStepsModel.expected := by
  decide

/-! ## 二、功勋荣誉章种类与入伍时间窗（第一条至第五条） -/

@[legal_source] def art1Source : LawSource.SourceText where
  provision := ⟨.pending "cmc_merit_medal_1988" "中华人民共和国中央军事委员会关于授予军队离休干部中国人民解放军功勋荣誉章的规定", "1988-07-01", 1, "1"⟩
  quotation := "第一条　中国人民解放军功勋荣誉章分为三种：中国人民解放军红星功勋荣誉章(分为两级)、中国人民解放军独立功勋荣誉章、中国人民解放军胜利功勋荣誉章。"

@[legal_source] def art2Source : LawSource.SourceText where
  provision := ⟨.pending "cmc_merit_medal_1988" "中华人民共和国中央军事委员会关于授予军队离休干部中国人民解放军功勋荣誉章的规定", "1988-07-01", 2, "1"⟩
  quotation := "第二条　中国人民解放军一级红星功勋荣誉章，授予下列人员：\n(一)1937年7月6日以前入伍或者参加革命工作，并在1965年5月21日以前曾被授予少将以上军衔的军队离休干部；\n(二)1937年7月6日以前入伍或者参加革命工作，并在1965年5月21日以前曾任省、部级以上领导职务的军队离休干部。"

@[legal_source] def art3Source : LawSource.SourceText where
  provision := ⟨.pending "cmc_merit_medal_1988" "中华人民共和国中央军事委员会关于授予军队离休干部中国人民解放军功勋荣誉章的规定", "1988-07-01", 3, "1"⟩
  quotation := "第三条　中国人民解放军二级红星功勋荣誉章，授予下列人员：\n(一)1937年7月6日以前入伍或者参加革命工作，并在1965年5月21日以前曾被授予大校以下军衔或者未被授予军衔的军队离休干部；\n(二)1937年7月6日以前入伍或者参加革命工作，并在1965年5月21日以前曾被授予少将以上军衔，但是1965年5月22日以后受降职、降级或者撤职处分的军队离休干部；\n(三)1937年7月6日以前入伍或者参加革命工作，并在1965年5月21日以前曾任省、部级以上领导职务，但是1965年5月22日以后受降职、降级或者撤职处分的军队离休干部。"

@[legal_source] def art4Source : LawSource.SourceText where
  provision := ⟨.pending "cmc_merit_medal_1988" "中华人民共和国中央军事委员会关于授予军队离休干部中国人民解放军功勋荣誉章的规定", "1988-07-01", 4, "1"⟩
  quotation := "第四条　中国人民解放军独立功勋荣誉章，授予1937年7月7日至1945年9月2日期间入伍或者参加革命工作的军队离休干部。"

@[legal_source] def art5Source : LawSource.SourceText where
  provision := ⟨.pending "cmc_merit_medal_1988" "中华人民共和国中央军事委员会关于授予军队离休干部中国人民解放军功勋荣誉章的规定", "1988-07-01", 5, "1"⟩
  quotation := "第五条　中国人民解放军胜利功勋荣誉章，授予1945年9月3日至1949年9月30日期间入伍或者参加革命工作的军队离休干部。"

/-- 第一条至第五条规定的四种功勋荣誉章（红星章分一级、二级，加独立章、胜利章）。 -/
@[legal_model, legal_non_action] inductive Medal where
  | redStarFirst   -- 中国人民解放军一级红星功勋荣誉章
  | redStarSecond  -- 中国人民解放军二级红星功勋荣誉章
  | independence   -- 中国人民解放军独立功勋荣誉章
  | victory        -- 中国人民解放军胜利功勋荣誉章
  deriving DecidableEq, Repr

@[legal_model] def statutoryMedals : List Medal :=
  [.redStarFirst, .redStarSecond, .independence, .victory]

@[legal_model] def statutoryMedalsModel : LegalModel (List Medal) :=
  ⟨{ source := art1Source
     methods := [.literal, .systematic]
     conclusion := "功勋荣誉章分为三种，其中红星功勋荣誉章分为两级，连同独立章、胜利章共四档具体荣誉章。"
     scopeNote := "仅限本规定第一至五条列明的章种与等级。"
     supporting :=
       [⟨approvalDecisionSource, .companionNorm, "全国人大常委会 1988-07-01 决定批准本规定。"⟩,
        ⟨art2Source, .relatedProvision, "第二条明列一级红星功勋荣誉章。"⟩,
        ⟨art3Source, .relatedProvision, "第三条明列二级红星功勋荣誉章。"⟩,
        ⟨art4Source, .relatedProvision, "第四条明列独立功勋荣誉章。"⟩,
        ⟨art5Source, .relatedProvision, "第五条明列胜利功勋荣誉章。"⟩] },
   statutoryMedals⟩

@[legal_model] def statutoryMedalsMapping : LegalModel.EnumerationMapping statutoryMedalsModel :=
  { entries :=
      [("中国人民解放军一级红星功勋荣誉章", [.redStarFirst]),
       ("中国人民解放军二级红星功勋荣誉章", [.redStarSecond]),
       ("中国人民解放军独立功勋荣誉章", [.independence]),
       ("中国人民解放军胜利功勋荣誉章", [.victory])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 按第二至五条划分的入伍或参加革命工作时间区间；`postFounding` 为 1949 年 10 月 1 日及以后的范围外区间。 -/
@[legal_model, legal_non_action] inductive ServicePeriod where
  | redStarPeriod       -- 1937年7月6日以前（含当日）
  | independencePeriod  -- 1937年7月7日至1945年9月2日期间（含起止日）
  | victoryPeriod       -- 1945年9月3日至1949年9月30日期间（含起止日）
  | postFounding        -- 1949年10月1日及以后（不在授予区间内）
  deriving DecidableEq, Repr

attribute [legal_auxiliary "1949年10月1日及以后入伍或参加革命工作的范围外期间，用于表达不在第二至五条授予区间内"] ServicePeriod.postFounding

@[legal_model] def statutoryServicePeriods : List ServicePeriod :=
  [.redStarPeriod, .independencePeriod, .victoryPeriod]

@[legal_model] def statutoryServicePeriodsModel : LegalModel (List ServicePeriod) :=
  ⟨{ source := art2Source
     methods := [.literal, .systematic]
     conclusion := "第二至五条以 1937-07-06/07、1945-09-02/03、1949-09-30 连续自然日无缝划分三个授予时间区间。"
     scopeNote := "仅划分入伍或参加革命工作时间窗，不替代离休干部身份及红星章分级核验。"
     supporting :=
       [⟨art3Source, .relatedProvision, "第三条沿用 1937年7月6日以前 时间窗。"⟩,
        ⟨art4Source, .relatedProvision, "第四条规定 1937年7月7日至1945年9月2日期间。"⟩,
        ⟨art5Source, .relatedProvision, "第五条规定 1945年9月3日至1949年9月30日期间。"⟩] },
   statutoryServicePeriods⟩

@[legal_model] def statutoryServicePeriodsMapping :
    LegalModel.EnumerationMapping statutoryServicePeriodsModel :=
  { entries :=
      [("1937年7月6日以前", [.redStarPeriod]),
       ("1937年7月7日至1945年9月2日期间", [.independencePeriod]),
       ("1945年9月3日至1949年9月30日期间", [.victoryPeriod])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 按经校验的 `YYYYMMDD` 公历日划分入伍或参加革命工作时间窗。 -/
@[legal_model] def classifyServicePeriod (enlistmentDay : Day) : ServicePeriod :=
  if enlistmentDay ≤ 19370706 then .redStarPeriod
  else if enlistmentDay ≤ 19450902 then .independencePeriod
  else if enlistmentDay ≤ 19490930 then .victoryPeriod
  else .postFounding

@[legal_model] def servicePeriodModel : LegalModel (Day → ServicePeriod) :=
  ⟨{ source := art2Source
     methods := [.literal, .systematic]
     conclusion := "因第二、三条“1937年7月6日以前”与第四条“1937年7月7日至1945年9月2日期间”、第五条“1945年9月3日至1949年9月30日期间”以相邻自然日衔接，各端点均为闭区间含当日；1949年9月30日之后落入范围外。"
     scopeNote := "输入须为经外部核定的合法公历日 YYYYMMDD；不处理入伍日期存在争议的事实查明。"
     supporting :=
       [⟨art3Source, .relatedProvision, "第三条同为 1937年7月6日以前。"⟩,
        ⟨art4Source, .relatedProvision, "第四条衔接 1937年7月7日至1945年9月2日。"⟩,
        ⟨art5Source, .relatedProvision, "第五条衔接 1945年9月3日至1949年9月30日。"⟩]
     assumptions := ["enlistmentDay 为有效公历日 YYYYMMDD 整数表示。"]
     externalFacts := ["实际入伍或参加革命工作日期须经组织档案核定。"] },
   classifyServicePeriod⟩

/-- 三个授予时间窗与范围外区间的精确充要刻画。 -/
theorem service_period_partition (d : Day) :
    (servicePeriodModel.expected d = .redStarPeriod ↔ d ≤ 19370706) ∧
    (servicePeriodModel.expected d = .independencePeriod ↔ 19370707 ≤ d ∧ d ≤ 19450902) ∧
    (servicePeriodModel.expected d = .victoryPeriod ↔ 19450903 ≤ d ∧ d ≤ 19490930) ∧
    (servicePeriodModel.expected d = .postFounding ↔ 19490930 < d) := by
  dsimp only [servicePeriodModel, classifyServicePeriod]
  by_cases h1 : d ≤ 19370706
  · simp only [h1, ↓reduceIte]
    refine ⟨by simp, ?_, ?_, ?_⟩
    · constructor <;> intro h; · cases h
      · exact absurd h.1 (Nat.not_le.mpr (Nat.lt_of_le_of_lt h1 (by decide)))
    · constructor <;> intro h; · cases h
      · exact absurd h.1 (Nat.not_le.mpr (Nat.lt_of_le_of_lt h1 (by decide)))
    · constructor <;> intro h; · cases h
      · exact absurd h (Nat.not_lt.mpr (Nat.le_trans h1 (by decide)))
  · by_cases h2 : d ≤ 19450902
    · simp only [h1, h2, ↓reduceIte]
      have h1' : 19370707 ≤ d := Nat.succ_le_of_lt (Nat.lt_of_not_ge h1)
      refine ⟨by simp, by simp [h1'], ?_, ?_⟩
      · constructor <;> intro h; · cases h
        · exact absurd h.1 (Nat.not_le.mpr (Nat.lt_of_le_of_lt h2 (by decide)))
      · constructor <;> intro h; · cases h
        · exact absurd h (Nat.not_lt.mpr (Nat.le_trans h2 (by decide)))
    · by_cases h3 : d ≤ 19490930
      · simp only [h1, h2, h3, ↓reduceIte]
        have h2' : 19450903 ≤ d := Nat.succ_le_of_lt (Nat.lt_of_not_ge h2)
        refine ⟨by simp, by simp, by simp [h2'], ?_⟩
        · constructor <;> intro h; · cases h
          · exact absurd h (Nat.not_lt.mpr h3)
      · simp only [h1, h2, h3, ↓reduceIte]
        have h3' : 19490930 < d := Nat.lt_of_not_ge h3
        exact ⟨by simp, by simp, by simp, by simp [h3']⟩

-- 临界日回归：各相邻自然日切换章种区间。
example :
    servicePeriodModel.expected 19370706 = .redStarPeriod ∧
    servicePeriodModel.expected 19370707 = .independencePeriod ∧
    servicePeriodModel.expected 19450902 = .independencePeriod ∧
    servicePeriodModel.expected 19450903 = .victoryPeriod ∧
    servicePeriodModel.expected 19490930 = .victoryPeriod ∧
    servicePeriodModel.expected 19491001 = .postFounding := by
  decide

/-! ## 三、红星功勋荣誉章分级与字面重叠分析（第二条、第三条） -/

/-- 第三条第（二）（三）项处分时间窗判断：仅 1965年5月22日以后（含当日）的降职、降级或撤职处分触发降级。 -/
@[legal_model] def inDemotionDowngradeWindow (sanctionDay : Day) : Bool :=
  decide (19650522 ≤ sanctionDay)

@[legal_model] def demotionWindowModel : LegalModel (Day → Bool) :=
  ⟨{ source := art3Source
     methods := [.literal, .systematic]
     conclusion := "第二、三条以 1965年5月21日以前（授衔/任职）与 1965年5月22日以后（处分）相邻自然日无缝切分，故 1965-05-22 及以后受降职、降级或撤职处分落入降级时间窗。"
     scopeNote := "仅判定处分日期是否落入 1965年5月22日以后，不判断处分种类是否属于降职、降级或撤职。"
     supporting := [⟨art2Source, .relatedProvision, "第二条以 1965年5月21日以前 界定授衔与任职时点。"⟩]
     assumptions := ["sanctionDay 为有效公历日 YYYYMMDD。"]
     externalFacts := ["处分性质及生效日期须经组织档案核定。"] },
   inDemotionDowngradeWindow⟩

/-- 1965-05-21 及之前的处分不触发第三条第（二）（三）项降级窗，1965-05-22 起触发。 -/
theorem demotion_window_iff (d : Day) :
    demotionWindowModel.expected d = true ↔ 19650522 ≤ d := by
  simp [demotionWindowModel, inDemotionDowngradeWindow]

example :
    demotionWindowModel.expected 19650521 = false ∧
    demotionWindowModel.expected 19650522 = true := by
  decide

/-- 红星功勋荣誉章分级所需的四项已核定事实（三值状态，未知不塌缩为否定）。 -/
@[legal_model] structure RedStarFacts where
  /-- 1965年5月21日以前曾被授予少将以上军衔（第二条第一项、第三条第二项） -/
  majorGeneralOrAbove : FactStatus
  /-- 1965年5月21日以前曾被授予大校以下军衔或者未被授予军衔（第三条第一项） -/
  seniorColonelOrBelowOrUnranked : FactStatus
  /-- 1965年5月21日以前曾任省、部级以上领导职务（第二条第二项、第三条第三项） -/
  provincialMinisterialOrAbove : FactStatus
  /-- 1965年5月22日以后受降职、降级或者撤职处分（第三条第二、三项） -/
  demotedAfter19650522 : FactStatus
  deriving DecidableEq, Repr

/-- 第二条纯字面匹配（不附加原文未明写的“未受处分”但书）。 -/
@[legal_model] def matchesArt2Literal (f : RedStarFacts) : FactStatus :=
  f.majorGeneralOrAbove.or f.provincialMinisterialOrAbove

@[legal_model] def art2LiteralModel : LegalModel (RedStarFacts → FactStatus) :=
  ⟨{ source := art2Source
     methods := [.literal]
     conclusion := "纯依第二条字面，满足少将以上军衔或省部级以上领导职务之一即命中；第二条自身未附但书。"
     scopeNote := "仅反映第二条字面要件，须与第三条第（二）（三）项降级例外对照。"
     externalFacts := ["军衔与领导职务历史记录须经档案核定。"] },
   matchesArt2Literal⟩

/-- 第三条纯字面匹配（含第（一）项及第（二）（三）项降级分支，不擅自给第（一）项增设“未任省部级以上”排除）。 -/
@[legal_model] def matchesArt3Literal (f : RedStarFacts) : FactStatus :=
  f.seniorColonelOrBelowOrUnranked.or
    ((f.majorGeneralOrAbove.or f.provincialMinisterialOrAbove).and f.demotedAfter19650522)

@[legal_model] def art3LiteralModel : LegalModel (RedStarFacts → FactStatus) :=
  ⟨{ source := art3Source
     methods := [.literal]
     conclusion := "纯依第三条字面，大校以下/未授衔，或少将以上/省部级以上且 1965-05-22 以后受降职降级撤职处分，均命中第三条。"
     scopeNote := "显性保留第三条第（一）项与第二条第（二）项的潜在字面重叠，以及第（二）（三）项与第二条的降级重叠。"
     supporting := [⟨art2Source, .relatedProvision, "对照第二条一级红星章要件。"⟩]
     externalFacts := ["军衔、领导职务及处分记录须经档案核定。"] },
   matchesArt3Literal⟩

/-- 通用法定裁决结果容器（参数化以适配不同结果载荷，保留暂缓、不授予与事实未定）。 -/
@[legal_model] inductive StatutoryResolution (α : Type) where
  | determined (value : α)  -- 确定适用某法定结果
  | deferred                -- 依第六条暂缓确定（待作出结论和处理后再确定）
  | denied                  -- 不授予（依第七条或超出入伍时间窗/主体范围）
  | undetermined            -- 关键事实未核定，保持未决
  deriving DecidableEq, Repr

/-- 第二、三条体系解释下的红星章分级判定：
1. 若具备少将以上军衔或省部级以上领导职务（高阶资格成立）：
   - 1965-05-22 后未受降职/降级/撤职处分 → 一级红星（含第二条第（二）项优先于第三条第（一）项之体系读法）；
   - 受该类处分 → 二级红星（第三条第（二）（三）项降级例外）；
   - 处分事实未定 → 保持未定。
2. 若高阶资格均已否定，且大校以下或未授衔成立 → 二级红星（第三条第（一）项）。
3. 若高阶资格未定，但大校以下/未授衔与 1965-05-22 后受处分均已证实 → 无论高阶资格成立与否均归入二级红星；否则保持未定。 -/
@[legal_model] def resolveRedStarGrade (f : RedStarFacts) : StatutoryResolution Medal :=
  let highTier := f.majorGeneralOrAbove.or f.provincialMinisterialOrAbove
  match highTier with
  | .established =>
    match f.demotedAfter19650522 with
    | .negated => .determined .redStarFirst
    | .established => .determined .redStarSecond
    | .undetermined => .undetermined
  | .negated =>
    match f.seniorColonelOrBelowOrUnranked with
    | .established => .determined .redStarSecond
    | .negated | .undetermined => .undetermined
  | .undetermined =>
    match f.seniorColonelOrBelowOrUnranked, f.demotedAfter19650522 with
    | .established, .established => .determined .redStarSecond
    | _, _ => .undetermined

@[legal_model] def redStarGradeModel : LegalModel (RedStarFacts → StatutoryResolution Medal) :=
  ⟨{ source := art2Source
     methods := [.literal, .systematic, .purposive]
     conclusion := "体系解释下，第三条第（二）（三）项作为第二条的降级例外；未受处分的省部级以上领导干部即使未授衔或为大校以下军衔，亦优先适用第二条第（二）项获一级红星章。"
     scopeNote := "仅在已确认入伍时间落入 1937-07-06 以前且无第六、七条阻却时适用。"
     supporting := [⟨art3Source, .relatedProvision, "第三条规定二级红星章及处分降级例外。"⟩]
     assumptions := ["体系上推定高阶一级资格优先于第三条第（一）项；字面重叠已另以独立定理显性化供法学复核。"]
     externalFacts := ["军衔、省部级以上领导职务及 1965-05-22 后处分情况须由组织核定。"] },
   resolveRedStarGrade⟩

/-- 体系分级下获得一级红星章的充要条件：至少具备少将以上军衔或省部级以上领导职务，且已排除 1965-05-22 后降职/降级/撤职处分。 -/
theorem red_star_first_iff (f : RedStarFacts) :
    redStarGradeModel.expected f = .determined .redStarFirst ↔
      (f.majorGeneralOrAbove = .established ∨ f.provincialMinisterialOrAbove = .established) ∧
      f.demotedAfter19650522 = .negated := by
  cases f with
  | mk mg sc pm dm =>
    cases mg <;> cases sc <;> cases pm <;> cases dm <;> decide

/-- 体系分级下处分降级定理：具备少将以上军衔或省部级以上领导职务，但 1965-05-22 后受降职/降级/撤职处分的，降为二级红星章。 -/
theorem red_star_demotion_downgrades (f : RedStarFacts)
    (hHigh : f.majorGeneralOrAbove = .established ∨ f.provincialMinisterialOrAbove = .established)
    (hDem : f.demotedAfter19650522 = .established) :
    redStarGradeModel.expected f = .determined .redStarSecond := by
  cases f with
  | mk mg sc pm dm =>
    cases mg <;> cases sc <;> cases pm <;> cases dm <;>
      simp_all [redStarGradeModel, resolveRedStarGrade, FactStatus.or]

/-- 反隐藏冲突定理 1（降级例外字面重叠）：少将以上且 1965-05-22 后受处分时，第二条与第三条纯字面同时成立；
体系解释通过将第三条第（二）（三）项读作降级例外消解冲突，判为二级红星章。 -/
theorem art2_art3_downgrade_literal_overlap :
    let f : RedStarFacts := ⟨.established, .negated, .negated, .established⟩
    art2LiteralModel.expected f = .established ∧
    art3LiteralModel.expected f = .established ∧
    redStarGradeModel.expected f = .determined .redStarSecond := by
  decide

/-- 反隐藏冲突定理 2（未授衔/大校以下但曾任省部级以上领导职务的字面重叠）：
第三条第（一）项未明文写明“且未曾任省、部级以上领导职务”，故该情形下第二条第（二）项与第三条第（一）项字面同时成立；
体系模型按高阶优先判为一级红星章，特将字面重叠留交法学复核。 -/
theorem art2p2_art3p1_unranked_minister_overlap :
    let f : RedStarFacts := ⟨.negated, .established, .established, .negated⟩
    art2LiteralModel.expected f = .established ∧
    art3LiteralModel.expected f = .established ∧
    redStarGradeModel.expected f = .determined .redStarFirst := by
  decide

-- 回归：处分事实未定时，即使高阶资格成立亦不得直接授予一级红星章。
example :
    redStarGradeModel.expected ⟨.established, .negated, .negated, .undetermined⟩ = .undetermined := by
  decide

/-! ## 四、授予资格综合判定、暂缓、排除与第十二条延伸主体（第六、七、八、十二条） -/

@[legal_source] def art6Source : LawSource.SourceText where
  provision := ⟨.pending "cmc_merit_medal_1988" "中华人民共和国中央军事委员会关于授予军队离休干部中国人民解放军功勋荣誉章的规定", "1988-07-01", 6, "1"⟩
  quotation := "第六条　犯有严重错误，尚未作出结论和处理的军队离休干部，待作出结论和处理后，再依照本规定确定是否授予功勋荣誉章。"

@[legal_source] def art7Source : LawSource.SourceText where
  provision := ⟨.pending "cmc_merit_medal_1988" "中华人民共和国中央军事委员会关于授予军队离休干部中国人民解放军功勋荣誉章的规定", "1988-07-01", 7, "1"⟩
  quotation := "第七条　1949年9月30日以前入伍或者参加革命工作，因犯有严重错误，不按照军队离休干部对待的，不授予功勋荣誉章。"

@[legal_source] def art8Source : LawSource.SourceText where
  provision := ⟨.pending "cmc_merit_medal_1988" "中华人民共和国中央军事委员会关于授予军队离休干部中国人民解放军功勋荣誉章的规定", "1988-07-01", 8, "1"⟩
  quotation := "第八条　授予军队离休干部中国人民解放军功勋荣誉章，由中央军事委员会决定，中央军事委员会主席颁布命令。"

@[legal_source] def art12Source : LawSource.SourceText where
  provision := ⟨.pending "cmc_merit_medal_1988" "中华人民共和国中央军事委员会关于授予军队离休干部中国人民解放军功勋荣誉章的规定", "1988-07-01", 12, "1"⟩
  quotation := "第十二条　在中国共产党各级顾问委员会、各级人民代表大会常务委员会、各级政治协商会议等组织担任职务而不在军队继续担任职务的军队干部，依照本规定授予中国人民解放军功勋荣誉章。"

/-- 第十二条列明的军队外部任职组织类型；`otherQualifyingOrg` 对应“等组织”开放兜底，须外部认定。 -/
@[legal_model, legal_non_action] inductive Art12Organization where
  | partyAdvisoryCommittee           -- 中国共产党各级顾问委员会
  | peopleCongressStandingCommittee  -- 各级人民代表大会常务委员会
  | cppcc                            -- 各级政治协商会议
  | otherQualifyingOrg               -- “等组织”兜底情形（非明列词项，须外部认定）
  deriving DecidableEq, Repr

attribute [legal_auxiliary "第十二条“等组织”开放兜底类别，非原文明列组织名称，须外部有权认定"] Art12Organization.otherQualifyingOrg

@[legal_model] def art12EnumeratedOrgs : List Art12Organization :=
  [.partyAdvisoryCommittee, .peopleCongressStandingCommittee, .cppcc]

@[legal_model] def art12EnumeratedOrgsModel : LegalModel (List Art12Organization) :=
  ⟨{ source := art12Source
     methods := [.literal]
     conclusion := "第十二条明列三类组织，并以“等组织”保留开放范围。"
     scopeNote := "仅列出明文组织；落入“等组织”须另有依据认定，不能由模型自动扩张。" },
   art12EnumeratedOrgs⟩

@[legal_model] def art12EnumeratedOrgsMapping :
    LegalModel.EnumerationMapping art12EnumeratedOrgsModel :=
  { entries :=
      [("中国共产党各级顾问委员会", [.partyAdvisoryCommittee]),
       ("各级人民代表大会常务委员会", [.peopleCongressStandingCommittee]),
       ("各级政治协商会议", [.cppcc])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 综合授予资格核验输入。 -/
@[legal_model] structure EligibilityInput where
  enlistmentDay : Day
  /-- 是否属于军队离休干部 -/
  retiredMilitaryCadre : FactStatus
  /-- 是否属于第十二条规定在党政政协等组织任职而不在军队继续任职的军队干部 -/
  art12ExternalPostCadre : FactStatus
  /-- 第六条：犯有严重错误，尚未作出结论和处理 -/
  seriousErrorPending : FactStatus
  /-- 第七条：因犯有严重错误，不按照军队离休干部对待 -/
  disqualifiedBySeriousError : FactStatus
  /-- 第二、三条红星章分级事实（仅 1937-07-06 以前入伍时参与判定） -/
  redStarFacts : RedStarFacts
  deriving DecidableEq, Repr

/-- 综合判定功勋荣誉章授予资格、暂缓与不授予结果（第二至七条、第十二条）。 -/
@[legal_model] def evaluateEligibility (x : EligibilityInput) : StatutoryResolution Medal :=
  match classifyServicePeriod x.enlistmentDay with
  | .postFounding => .denied
  | period =>
    match x.disqualifiedBySeriousError with
    | .established => .denied
    | disq =>
      let subjectEligible := x.retiredMilitaryCadre.or x.art12ExternalPostCadre
      match subjectEligible with
      | .negated => .denied
      | .undetermined => .undetermined
      | .established =>
        match disq with
        | .established => .denied
        | .undetermined => .undetermined
        | .negated =>
          match x.seriousErrorPending with
          | .established => .deferred
          | .undetermined => .undetermined
          | .negated =>
            match period with
            | .redStarPeriod => resolveRedStarGrade x.redStarFacts
            | .independencePeriod => .determined .independence
            | .victoryPeriod => .determined .victory
            | .postFounding => .denied

@[legal_model] def eligibilityModel : LegalModel (EligibilityInput → StatutoryResolution Medal) :=
  ⟨{ source := art6Source
     methods := [.literal, .systematic]
     conclusion := "综合第二至七条及第十二条：超出 1949-09-30 时间窗、不属离休干部及第十二条干部范围或触及第七条排除的不授予；触及第六条严重错误尚未结论处理的暂缓确定；其余按入伍时间窗及红星章分级确定章种。"
     scopeNote := "仅判定是否具备法定授予资格及应授章种，不替代第八条中央军委决定及中央军委主席颁布命令的授勋程序。"
     supporting :=
       [⟨approvalDecisionSource, .companionNorm, "全国人大常委会决定批准本规定。"⟩,
        ⟨art2Source, .relatedProvision, "第二条一级红星章。"⟩,
        ⟨art3Source, .relatedProvision, "第三条二级红星章。"⟩,
        ⟨art4Source, .relatedProvision, "第四条独立功勋荣誉章。"⟩,
        ⟨art5Source, .relatedProvision, "第五条胜利功勋荣誉章。"⟩,
        ⟨art7Source, .relatedProvision, "第七条严重错误不按军队离休干部对待的不授予。"⟩,
        ⟨art8Source, .relatedProvision, "第八条规定由中央军委决定、军委主席颁布命令。"⟩,
        ⟨art12Source, .relatedProvision, "第十二条延伸适用至在顾委、人大常委会、政协等组织任职而不在军队继续任职的军队干部。"⟩]
     assumptions := ["第十二条“依照本规定授予”在模型中同样受第六条暂缓与第七条排除约束。"]
     externalFacts := ["入伍日期、离休干部或第十二条干部身份、严重错误结论与处理状态须经组织核定。"] },
   evaluateEligibility⟩

/-- 第七条排除优先于任何时间窗与分级：凡因犯严重错误不按军队离休干部对待者，一律不授予。 -/
theorem art7_disqualification_denies (x : EligibilityInput)
    (h : x.disqualifiedBySeriousError = .established) :
    eligibilityModel.expected x = .denied := by
  unfold eligibilityModel evaluateEligibility
  dsimp only
  cases hP : classifyServicePeriod x.enlistmentDay <;> simp [h]

/-- 第六条暂缓定理：主体适格、在授予时间窗内、未触及第七条排除，但犯严重错误尚未作出结论和处理者，暂缓确定而非直接否定或授予。 -/
theorem art6_pending_serious_error_defers (x : EligibilityInput)
    (hDate : x.enlistmentDay ≤ 19490930)
    (hSubj : x.retiredMilitaryCadre = .established ∨ x.art12ExternalPostCadre = .established)
    (hNoDisq : x.disqualifiedBySeriousError = .negated)
    (hPend : x.seriousErrorPending = .established) :
    eligibilityModel.expected x = .deferred := by
  have hNotPost : classifyServicePeriod x.enlistmentDay ≠ .postFounding := by
    intro hp
    have hGt : 19490930 < x.enlistmentDay := (service_period_partition x.enlistmentDay).2.2.2.mp hp
    exact Nat.not_lt.mpr hDate hGt
  have hSubjEst : (x.retiredMilitaryCadre.or x.art12ExternalPostCadre) = .established := by
    cases hSubj with
    | inl h1 => simp [h1, FactStatus.or]
    | inr h2 => cases x.retiredMilitaryCadre <;> simp [h2, FactStatus.or]
  unfold eligibilityModel evaluateEligibility
  dsimp only
  cases hP : classifyServicePeriod x.enlistmentDay
  · simp [hNoDisq, hSubjEst, hPend]
  · simp [hNoDisq, hSubjEst, hPend]
  · simp [hNoDisq, hSubjEst, hPend]
  · exact absurd hP hNotPost

/-- 第四、五条与第十二条协同定理：抗战或解放战争时期入伍的适格干部（含第十二条外部任职军队干部），无第六、七条阻却时直接确定独立章或胜利章，不依赖红星章军衔事实。 -/
theorem independence_and_victory_award_of (x : EligibilityInput)
    (hSubj : x.retiredMilitaryCadre = .established ∨ x.art12ExternalPostCadre = .established)
    (hNoDisq : x.disqualifiedBySeriousError = .negated)
    (hNoPend : x.seriousErrorPending = .negated) :
    (19370707 ≤ x.enlistmentDay ∧ x.enlistmentDay ≤ 19450902 →
      eligibilityModel.expected x = .determined .independence) ∧
    (19450903 ≤ x.enlistmentDay ∧ x.enlistmentDay ≤ 19490930 →
      eligibilityModel.expected x = .determined .victory) := by
  have hSubjEst : (x.retiredMilitaryCadre.or x.art12ExternalPostCadre) = .established := by
    cases hSubj with
    | inl h1 => simp [h1, FactStatus.or]
    | inr h2 => cases x.retiredMilitaryCadre <;> simp [h2, FactStatus.or]
  constructor
  · intro hWin
    have hP : classifyServicePeriod x.enlistmentDay = .independencePeriod :=
      (service_period_partition x.enlistmentDay).2.1.mpr hWin
    simp [eligibilityModel, evaluateEligibility, hP, hNoDisq, hSubjEst, hNoPend]
  · intro hWin
    have hP : classifyServicePeriod x.enlistmentDay = .victoryPeriod :=
      (service_period_partition x.enlistmentDay).2.2.1.mpr hWin
    simp [eligibilityModel, evaluateEligibility, hP, hNoDisq, hSubjEst, hNoPend]

-- 回归：第十二条干部（非离休干部但满足第十二条）在 1945-09-03 入伍获胜利章；1949-10-01 入伍不授予。
example :
    let neutral : RedStarFacts := ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩
    eligibilityModel.expected ⟨19450903, .negated, .established, .negated, .negated, neutral⟩ =
      .determined .victory ∧
    eligibilityModel.expected ⟨19491001, .established, .negated, .negated, .negated, neutral⟩ =
      .denied := by
  decide

-- 非离休干部兼任政协与军队职务时，第十二条身份为否；该身份尚未核定时保留未定。
example :
    let neutral : RedStarFacts := ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩
    let result := fun status =>
      eligibilityModel.expected ⟨19450903, .negated, status, .negated, .negated, neutral⟩
    result .negated = .denied ∧ result .undetermined = .undetermined := by decide

/-! ## 五、军内优待、判刑后剥夺与禁止行为及遗失补发边界（第九条至第十一条） -/

@[legal_source] def art9Source : LawSource.SourceText where
  provision := ⟨.pending "cmc_merit_medal_1988" "中华人民共和国中央军事委员会关于授予军队离休干部中国人民解放军功勋荣誉章的规定", "1988-07-01", 9, "1"⟩
  quotation := "第九条　对授予中国人民解放军功勋荣誉章的人员，在军内给予下列优待：\n(一)根据实际情况，安排他们参加重大节日集会和阅兵活动，有的可以安排上主席台、观礼台、检阅台；\n(二)根据实际情况，邀请他们观看所在地区部队的军事演习；\n(三)根据实际情况，优先聘请在某方面有专长或者有建树的人员担任荣誉职务；\n(四)发给定额荣誉金。"

@[legal_source] def art10Source : LawSource.SourceText where
  provision := ⟨.pending "cmc_merit_medal_1988" "中华人民共和国中央军事委员会关于授予军队离休干部中国人民解放军功勋荣誉章的规定", "1988-07-01", 10, "1"⟩
  quotation := "第十条　授予中国人民解放军功勋荣誉章的人员，触犯刑律被判刑的，是否剥夺其功勋荣誉章，由中央军事委员会决定。被剥夺功勋荣誉章的人员，不再享受本规定第九条所列各项优待。"

@[legal_source] def art11Source : LawSource.SourceText where
  provision := ⟨.pending "cmc_merit_medal_1988" "中华人民共和国中央军事委员会关于授予军队离休干部中国人民解放军功勋荣誉章的规定", "1988-07-01", 11, "1"⟩
  quotation := "第十一条　中国人民解放军功勋荣誉章及其证书，不得伪造、冒领、出卖，违者予以惩处。功勋荣誉章遗失的，不予补发。"

/-- 第九条列明的四项军内优待。 -/
@[legal_model, legal_non_action] inductive Privilege where
  | majorCeremonyAndParade  -- 重大节日集会和阅兵活动
  | militaryExerciseViewing -- 观看所在地区部队的军事演习
  | honoraryPostPriority    -- 优先聘请担任荣誉职务
  | fixedHonorAllowance     -- 发给定额荣誉金
  deriving DecidableEq, Repr

@[legal_model] def art9Privileges : List Privilege :=
  [.majorCeremonyAndParade, .militaryExerciseViewing, .honoraryPostPriority, .fixedHonorAllowance]

@[legal_model] def art9PrivilegesModel : LegalModel (List Privilege) :=
  ⟨{ source := art9Source
     methods := [.literal]
     conclusion := "第九条明列四项军内优待，其中前三项均附“根据实际情况”之实施裁量，第四项为发给定额荣誉金。"
     scopeNote := "仅列出法定优待种类，不核定定额荣誉金标准或具体活动安排。" },
   art9Privileges⟩

@[legal_model] def art9PrivilegesMapping : LegalModel.EnumerationMapping art9PrivilegesModel :=
  { entries :=
      [("重大节日集会和阅兵活动", [.majorCeremonyAndParade]),
       ("观看所在地区部队的军事演习", [.militaryExerciseViewing]),
       ("优先聘请在某方面有专长或者有建树的人员担任荣誉职务", [.honoraryPostPriority]),
       ("发给定额荣誉金", [.fixedHonorAllowance])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第十条第一句：仅当人员已被授予功勋荣誉章且触犯刑律被判刑时，触发中央军事委员会决定是否剥夺的权限条件。 -/
@[legal_model] def cmcDeprivationPowerTriggered (awarded criminallySentenced : FactStatus) : FactStatus :=
  awarded.and criminallySentenced

@[legal_model] def deprivationPowerModel : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art10Source
     methods := [.literal]
     conclusion := "被授予功勋荣誉章的人员触犯刑律被判刑的，触发由中央军委决定是否剥夺的裁量程序，而非自动剥夺。"
     scopeNote := "仅判断是否触发中央军委剥夺裁量权限，不推定中央军委必然作出剥夺决定。"
     externalFacts := ["是否已获授功勋荣誉章及是否触犯刑律被判刑须经生效档案与裁判核定。"] },
   cmcDeprivationPowerTriggered⟩

/-- 第十条第二句与第九条衔接：已获授且未被中央军委剥夺者继续享受第九条优待；被剥夺者不再享受。 -/
@[legal_model] def retainsArt9Privileges (awarded deprivedByCmc : FactStatus) : FactStatus :=
  awarded.and deprivedByCmc.not

@[legal_model] def privilegeRetentionModel : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art10Source
     methods := [.literal, .systematic]
     conclusion := "第九条优待的丧失以“被剥夺功勋荣誉章”为直接要件；仅被判刑而未经中央军委决定剥夺的，不自动丧失优待。"
     scopeNote := "仅判断是否有权继续享受第九条优待，不涉及服刑期间实际参加军内活动等事实履行问题。"
     supporting := [⟨art9Source, .relatedProvision, "第九条列明被终止的各项军内优待。"⟩]
     externalFacts := ["中央军委是否已作出剥夺功勋荣誉章的决定须另行核实。"] },
   retainsArt9Privileges⟩

/-- 第十条第一句充要条件：已获授且触犯刑律被判刑，方触发中央军委剥夺裁量。 -/
theorem deprivation_power_iff (awarded sentenced : FactStatus) :
    deprivationPowerModel.expected awarded sentenced = .established ↔
      awarded = .established ∧ sentenced = .established := by
  cases awarded <;> cases sentenced <;> decide

/-- 第十条第二句三值结果刻画：对已获授人员，未剥夺则保留优待、已剥夺则不再享受、未核定则保留未定。 -/
theorem privilege_retention_cases (deprived : FactStatus) :
    (privilegeRetentionModel.expected .established deprived = .established ↔ deprived = .negated) ∧
    (privilegeRetentionModel.expected .established deprived = .negated ↔ deprived = .established) ∧
    (privilegeRetentionModel.expected .established deprived = .undetermined ↔ deprived = .undetermined) := by
  cases deprived <;> decide

/-- 反例定理：触犯刑律被判刑本身仅触发中央军委裁量，若中央军委尚未决定剥夺，不得直接推定丧失第九条优待。 -/
theorem sentence_alone_does_not_terminate_privileges :
    deprivationPowerModel.expected .established .established = .established ∧
    privilegeRetentionModel.expected .established .negated = .established ∧
    privilegeRetentionModel.expected .established .established = .negated := by
  decide

/-- 第十一条第一句列明的三类禁止行为。 -/
@[legal_model, legal_action] inductive ProhibitedAct where
  | forge            -- 伪造
  | fraudulentClaim  -- 冒领
  | sell             -- 出卖
  deriving DecidableEq, Repr

@[legal_model] def art11ProhibitedActs : List ProhibitedAct :=
  [.forge, .fraudulentClaim, .sell]

@[legal_model] def art11ProhibitedActsModel : LegalModel (List ProhibitedAct) :=
  ⟨{ source := art11Source
     methods := [.literal]
     conclusion := "第十一条禁止对功勋荣誉章及其证书实施伪造、冒领、出卖三种行为，违者予以惩处。"
     scopeNote := "仅列明禁止行为种类；具体惩处种类与程序由实施办法及相关法律规定。" },
   art11ProhibitedActs⟩

@[legal_model] def art11ProhibitedActsMapping : LegalModel.EnumerationMapping art11ProhibitedActsModel :=
  { entries := [("伪造", [.forge]), ("冒领", [.fraudulentClaim]), ("出卖", [.sell])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第十一条第一句的行为适配，禁止效果限于本条所列标的。 -/
@[legal_model] def art11ProhibitedActAdapter : LegalModel (ProhibitedAct → List Action) :=
  ⟨{ source := art11Source
     methods := [.literal]
     conclusion := "任何人不得伪造、冒领或出卖功勋荣誉章及其证书。"
     scopeNote := "仅映射三种行为，不从共享动作推定处罚种类或程序。" },
   fun
     | .forge => [.forge]
     | .fraudulentClaim => [.fraudulentlyClaim]
     | .sell => [.sell]⟩

/-- 第十一条保护的两类实物标的：功勋荣誉章与证书。 -/
@[legal_model, legal_non_action] inductive HonorItem where
  | medal        -- 中国人民解放军功勋荣誉章
  | certificate  -- 证书
  deriving DecidableEq, Repr

@[legal_model] def art11ProtectedItems : List HonorItem :=
  [.medal, .certificate]

@[legal_model] def art11ProtectedItemsModel : LegalModel (List HonorItem) :=
  ⟨{ source := art11Source
     methods := [.literal]
     conclusion := "第十一条第一句同时保护功勋荣誉章与其证书。"
     scopeNote := "与同条第二句“功勋荣誉章遗失的，不予补发”的标的差异对照使用。" },
   art11ProtectedItems⟩

@[legal_model] def art11ProtectedItemsMapping : LegalModel.EnumerationMapping art11ProtectedItemsModel :=
  { entries := [("中国人民解放军功勋荣誉章", [.medal]), ("证书", [.certificate])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第十一条第二句遗失补发规则：功勋荣誉章遗失明确不予补发；证书遗失是否补发条文未明言，保持未定（规范空白）。 -/
@[legal_model] def replacementAllowedWhenLost : HonorItem → FactStatus
  | .medal => .negated
  | .certificate => .undetermined

@[legal_model] def lostItemReplacementModel : LegalModel (HonorItem → FactStatus) :=
  ⟨{ source := art11Source
     methods := [.literal, .systematic]
     conclusion := "第十一条第一句并列规定“功勋荣誉章及其证书”，第二句仅规定“功勋荣誉章遗失的，不予补发”；证书遗失能否补发须查第十三条实施办法，模型不擅自推定禁止或允许。"
     scopeNote := "仅反映第十一条字面边界，不替代总政治部实施办法。"
     assumptions := ["不将“功勋荣誉章遗失的，不予补发”扩张解释至证书，亦不反推证书必然可补发。"] },
   replacementAllowedWhenLost⟩

/-- 规范空白见证定理：功勋荣誉章遗失确定不予补发，而证书遗失在第十一条文本下保持未定。 -/
theorem lost_medal_not_reissued_certificate_open :
    lostItemReplacementModel.expected .medal = .negated ∧
    lostItemReplacementModel.expected .certificate = .undetermined := by
  decide

end CnLaw.Semantics.MeritMedal
