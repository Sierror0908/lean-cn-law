import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 形式化范围：全国人大常委会关于批准《国务院关于安置老弱病残干部的暂行办法》的决议及所附暂行办法（1978 年文本）

- 法源一：《全国人民代表大会常务委员会关于批准《国务院关于安置老弱病残干部的暂行办法》的决议》（`cn_04_002`，1978-05-24 通过，第五届全国人大常委会第二次会议）。
- 法源二：所原则批准之《国务院关于安置老弱病残干部的暂行办法》（1978-05-24 原则批准；官方全文来源：`https://www.12371.cn/2021/02/01/ARTI1612172658191757.shtml`）。

## 阅读导航与建模边界
1. **批准决议（`cn_04_002`）**：形式化第五届全国人大常委会第二次会议“决定”“原则批准”动作及跨专题共享动作适配。
2. **适用范围与参照上限（暂行办法第 15 条）**：区分直接适用主体（党政机关、群众团体、全民所有制企事业单位干部及委派到集体所有制单位的国家干部）与集体所有制单位参照适用及其“不得高于本办法所定标准”上限。
3. **离职休养（第 3 条）**：丧失工作能力且符合三类历史职务/参加革命工作时间边界的干部，可离职休养、工资照发。
4. **退休条件、退休费阶梯、最低保障与就高原则（第 4 条）**：
   - 第 1 款三项退休条件（年龄+工龄、提前病退、因工致残）；
   - 第 3 款抗日战争 90%、解放战争 80%、建国后 75%/70%/60% 与 25 元（2500 分）最低保障；
   - 第 4 款因工致残 90%/80%、35 元（3500 分）最低保障及“同时具备两项以上退休条件，应当按最高的标准发给”。
   - 显性对照就高原则的两种读法（按含保底后实际金额就高 vs 先按比例就高），证出低标准工资（≤ 3888 分）下两读法的分歧域。
5. **荣誉/特殊贡献加发与原标准工资上限（第 5 条）**：5%–15% 提高幅度，对照“保底优先（封顶比例不低于第 4 条最低保障）”与“硬性按原标准工资封顶”两种读法，证出后者在原标准工资低于第 4 条保底额时会发生倒挂。
6. **退职与退休二分（第 6 条）**：完全丧失工作能力但不具备退休条件的干部应当退职，按 40% 发给生活费且不低于 20 元（2000 分）；证出完全丧失工作能力情形下退休与退职互斥且完备。
7. **易地安家补助费（第 8 条）**：离休/退休干部一般 150 元（15000 分）、大中城市到农村 300 元（30000 分）；退职干部为本人两个月标准工资，证出高标准工资退职干部安家补助费可超过离退休定额的临界点。
8. **过渡调整条款（第 16 条）**：已退休干部改按新标准时，解放战争时期参加革命工作且工作年限不满 20 年的仅按 75%（新退休为 80%），且差额不予补发。

## 共用计算口径与未决边界
- 金额统一以人民币整数“分”（`Nat`，1 元 = 100 分）计量；百分比乘除采用整数截断（`wage * rate / 100`），舍入零头处理未在条文规定，列作显式建模约定。
- 年龄、参加革命工作年限、医院证明完全丧失工作能力、因工致残、饮食起居扶助需求、荣誉保持状态及干部编制身份均须外部核定。
- 本办法后续是否经国家新规修改、替代或废止，不在 1978 年文本内推定，留待法学复核。
-/
namespace CnLaw.Semantics.Administrative.ResettleCadres

open CnLaw CnLaw.LawSource CnLaw.Interpretation

/-! ## 一、全国人大常委会批准决议（cn_04_002，1978-05-24） -/

@[legal_source] def resolutionSource : SourceText where
  provision := ⟨.registered "cn_04_002", "1978-05-24", ArticleId.body, "2"⟩
  quotation := "第五届全国人民代表大会常务委员会第二次会议决定：原则批准《国务院关于安置老弱病残干部的暂行办法》。"

/-- 批准决议中的两项规范行为：作出决定、原则批准。 -/
@[legal_model, legal_action] inductive ResolutionAction where
  | decide
  | approveInPrinciple
  deriving DecidableEq, Repr

/-- 将批准决议行为适配到跨专题共享抽象动作词汇，不扩大常委会其他职权。 -/
@[legal_model] def resolutionActionToShared : ResolutionAction → List CnLaw.Semantics.Shared.ActionVocabulary.Action
  | .decide => [.decide]
  | .approveInPrinciple => [.approve]

@[legal_model] def resolutionActionAdapter :
    LegalModel (ResolutionAction → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  ⟨{ source := resolutionSource
     methods := [.literal]
     conclusion := "决议正文载明『决定』与『原则批准』两项动作，分别对应共享动作词汇中的决定与批准。"
     scopeNote := "仅限 1978 年 5 月 24 日第五届全国人大常委会第二次会议本决议，不推定其他批准权限。" },
   resolutionActionToShared⟩

@[legal_model] def resolutionActions : LegalModel (List ResolutionAction) :=
  ⟨{ source := resolutionSource
     methods := [.literal]
     conclusion := "第五届全国人大常委会第二次会议以决定方式原则批准所附暂行办法。"
     scopeNote := "仅记录本决议明列的两项动作，不自行判断被批准办法此后是否修改或废止。" },
   [.decide, .approveInPrinciple]⟩

@[legal_model] def resolutionActionsMapping : LegalModel.EnumerationMapping resolutionActions :=
  { entries := [("决定", [.decide]), ("原则批准", [.approveInPrinciple])]
    termsPresent := by decide
    distinctTerms := by simp
    distinctValues := by decide
    complete := by decide }

/-- 决议的法定核心要素记录：批准机关、会议届次、通过日期与被批准文件名称。 -/
@[legal_model] structure ResolutionRecord where
  organ : String
  session : String
  adoptedDate : String
  approvedTitle : String
  actions : List ResolutionAction
  deriving DecidableEq

@[legal_model] def resolution1978Record : ResolutionRecord :=
  { organ := "全国人民代表大会常务委员会"
    session := "第五届全国人民代表大会常务委员会第二次会议"
    adoptedDate := "1978-05-24"
    approvedTitle := "国务院关于安置老弱病残干部的暂行办法"
    actions := resolutionActions.expected }

@[legal_model] def resolutionRecordBinding : LegalModel ResolutionRecord :=
  ⟨{ source := resolutionSource
     methods := [.literal]
     conclusion := "固定本决议的通过机关、会议届次、1978-05-24 日期与被原则批准办法全称。"
     scopeNote := "核对决议本身规范要素；镜像稿通过日期括号行略去会议届次，正文主句与官方网页完全一致。" },
   resolution1978Record⟩

/-- 决议确含原则批准动作且指向《国务院关于安置老弱病残干部的暂行办法》。 -/
theorem resolution_approves_measures :
    resolution1978Record.actions.contains .approveInPrinciple = true ∧
      resolution1978Record.approvedTitle = "国务院关于安置老弱病残干部的暂行办法" := by
  decide

/-! ## 二、暂行办法适用范围与参照上限（第 15 条） -/

@[legal_source] def art15p1Source : SourceText where
  provision := ⟨.pending "sc_1978_resettle_cadres" "国务院关于安置老弱病残干部的暂行办法", "1978-05-24", 15, "1"⟩
  quotation := "本办法适用于党政机关、群众团体和全民所有制的企业、事业单位的干部，以及因工作需要由组织委派到集体所有制的企业、事业单位工作的国家干部。"

@[legal_source] def art15p2Source : SourceText where
  provision := ⟨.pending "sc_1978_resettle_cadres" "国务院关于安置老弱病残干部的暂行办法", "1978-05-24", 15, "2"⟩
  quotation := "集体所有制的企业、事业单位老弱病残干部的安置，各省、市、自治区革命委员会可以参照本办法作出具体规定，其各项待遇，不得高于本办法所定的标准。"

/-- 第 15 条区分的五类干部来源：前四类直接适用，第五类由省级参照制定且不得高于本办法标准。 -/
@[legal_model, legal_non_action] inductive CadreCategory where
  | partyStateOrgan
  | massOrganization
  | stateOwnedEnterpriseOrInstitution
  | delegatedToCollective
  | collectiveOwnCadre
  deriving DecidableEq, Repr

@[legal_model] def directScopeCategories : LegalModel (List CadreCategory) :=
  ⟨{ source := art15p1Source
     methods := [.literal]
     conclusion := "党政机关、群众团体、全民所有制企事业单位干部及组织委派到集体所有制企事业单位工作的国家干部直接适用本办法。"
     scopeNote := "仅判断单位性质与委派身份归属，实际干部身份须由组织人事部门核定。"
     supporting := [⟨resolutionSource, .relatedProvision, "由全国人大常委会原则批准所附暂行办法。"⟩]
     externalFacts := ["主体是否具有国家干部身份及是否系组织委派。"] },
   [.partyStateOrgan, .massOrganization, .stateOwnedEnterpriseOrInstitution, .delegatedToCollective]⟩

@[legal_model] def directScopeMapping : LegalModel.EnumerationMapping directScopeCategories :=
  { entries :=
      [("党政机关", [.partyStateOrgan]),
       ("群众团体", [.massOrganization]),
       ("全民所有制的企业、事业单位的干部", [.stateOwnedEnterpriseOrInstitution]),
       ("因工作需要由组织委派到集体所有制的企业、事业单位工作的国家干部", [.delegatedToCollective])]
    termsPresent := by decide
    distinctTerms := by simp
    distinctValues := by decide
    complete := by decide }

@[legal_model] def referenceScopeCategories : LegalModel (List CadreCategory) :=
  ⟨{ source := art15p2Source
     methods := [.literal]
     conclusion := "集体所有制企事业单位自有老弱病残干部由各省、市、自治区革命委员会参照本办法作出具体规定。"
     scopeNote := "参照适用不等于直接适用，且各项待遇不得高于本办法所定标准。" },
   [.collectiveOwnCadre]⟩

@[legal_model] def referenceScopeMapping : LegalModel.EnumerationMapping referenceScopeCategories :=
  { entries := [("集体所有制的企业、事业单位老弱病残干部", [.collectiveOwnCadre])]
    termsPresent := by decide
    distinctTerms := by simp
    distinctValues := by decide
    complete := by decide }

/-- 判断某类干部是否直接适用本办法（第 15 条第 1 款）。 -/
@[legal_model] def directlyCovered (cat : CadreCategory) : Bool :=
  directScopeCategories.expected.contains cat

/-- 判断省级为集体所有制单位规定的某项待遇是否符合第 15 条第 2 款上限（不得高于本办法所定标准）。 -/
@[legal_model] def collectiveBenefitAllowed (localBenefitFen statutoryBenefitFen : Nat) : Bool :=
  decide (localBenefitFen ≤ statutoryBenefitFen)

@[legal_model] def scopeAndCeilingBinding :=
  LegalModel.mk
    { source := art15p1Source
      methods := [.literal, .systematic]
      conclusion := "直接适用范围限于第 15 条第 1 款四类干部；集体所有制企事业单位参照规定须满足待遇不高于本办法标准。"
      scopeNote := "跨第 15 条第 1、2 款组合判断，不替代各省、市、自治区具体实施细则。"
      supporting := [⟨art15p2Source, .relatedProvision, "集体所有制单位参照适用及其待遇上限。"⟩] }
    (directlyCovered, collectiveBenefitAllowed)

/-- 集体所有制企事业单位自有干部不直接适用本办法；其余四类均直接适用。 -/
theorem directlyCovered_iff (cat : CadreCategory) :
    directlyCovered cat = true ↔ cat ≠ .collectiveOwnCadre := by
  cases cat <;> decide

/-- 参照规定待遇不得高于本办法标准：严格高于即不合规，等于或低于均合规。 -/
theorem collectiveBenefitAllowed_iff (localFen statutoryFen : Nat) :
    collectiveBenefitAllowed localFen statutoryFen = true ↔ localFen ≤ statutoryFen := by
  simp [collectiveBenefitAllowed]

/-! ## 三、离职休养条件与工资照发（第 3 条） -/

@[legal_source] def art3Source : SourceText where
  provision := ⟨.pending "sc_1978_resettle_cadres" "国务院关于安置老弱病残干部的暂行办法", "1978-05-24", 3, "1"⟩
  quotation := "对于丧失工作能力，一九四九年九月底以前参加革命工作的地委正副书记、行政公署正副专员及相当职务以上的干部；一九四二年底以前参加革命工作的县委正副书记、革命委员会正副主任及相当职务的干部；一九三七年七月七日以前参加革命工作的干部，可以离职休养，工资照发。"

/-- 第 3 条明列的三类可离职休养干部群体（不含“丧失工作能力”这一共同前提）。 -/
@[legal_model, legal_non_action] inductive LeaveCohort where
  | pre194909PrefecturalOrAbove
  | pre194212CountyOrEquiv
  | pre19370707Cadre
  deriving DecidableEq, Repr

@[legal_model] def leaveCohorts : LegalModel (List LeaveCohort) :=
  ⟨{ source := art3Source
     methods := [.literal]
     conclusion := "第 3 条明列三类按参加革命工作时间与职务界定的离职休养对象群体。"
     scopeNote := "是否达到相应职务或相当职务及参加革命工作时间须由组织核定。"
     externalFacts := ["参加革命工作时间及相应职务/相当职务认定。"] },
   [.pre194909PrefecturalOrAbove, .pre194212CountyOrEquiv, .pre19370707Cadre]⟩

@[legal_model] def leaveCohortsMapping : LegalModel.EnumerationMapping leaveCohorts :=
  { entries :=
      [("地委正副书记、行政公署正副专员及相当职务以上的干部", [.pre194909PrefecturalOrAbove]),
       ("县委正副书记、革命委员会正副主任及相当职务的干部", [.pre194212CountyOrEquiv]),
       ("一九三七年七月七日以前参加革命工作的干部", [.pre19370707Cadre])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第 3 条离职休养资格判定：须同时满足丧失工作能力且属于三类群体之一。 -/
@[legal_model] def eligibleForLeave (lostCapacity : Bool) (cohort : Option LeaveCohort) : Bool :=
  lostCapacity && cohort.isSome

/-- 离职休养待遇：工资照发（按原标准工资 100% 计发，单位：分）。 -/
@[legal_model] def leavePayFen (standardWageFen : Nat) : Nat :=
  standardWageFen

@[legal_model] def leaveRuleBinding :=
  LegalModel.mk
    { source := art3Source
      methods := [.literal]
      conclusion := "丧失工作能力且属于三类明列群体之一的干部可以离职休养，工资照发。"
      scopeNote := "仅判定第 3 条本身条件，不涉及后续国家离休政策放宽或调整。"
      externalFacts := ["是否丧失工作能力，以及是否属于三类群体之一。"] }
    (eligibleForLeave, leavePayFen)

/-- 第 3 条离职休养须同时具备丧失工作能力与法定群体资格，缺一不可。 -/
theorem eligibleForLeave_iff (lostCapacity : Bool) (cohort : Option LeaveCohort) :
    eligibleForLeave lostCapacity cohort = true ↔ lostCapacity = true ∧ cohort.isSome = true := by
  cases lostCapacity <;> cases cohort <;> simp [eligibleForLeave]

/-! ## 四、退休条件、退休费比例阶梯、保底与就高原则（第 4 条） -/

@[legal_source] def art4p1Source : SourceText where
  provision := ⟨.pending "sc_1978_resettle_cadres" "国务院关于安置老弱病残干部的暂行办法", "1978-05-24", 4, "1"⟩
  quotation := "党政机关、群众团体、企业、事业单位的干部，符合下列条件之一的，都可以退休：(一)男年满六十周岁，女年满五十五周岁，参加革命工作年限满十年的；(二)男年满五十周岁，女年满四十五周岁，参加革命工作年限满十年，经过医院证明完全丧失工作能力的；(三)因工致残，经过医院证明完全丧失工作能力的。"

@[legal_source] def art4p3Source : SourceText where
  provision := ⟨.pending "sc_1978_resettle_cadres" "国务院关于安置老弱病残干部的暂行办法", "1978-05-24", 4, "3"⟩
  quotation := "符合本条(一)项或(二)项条件，抗日战争时期参加革命工作的，按本人标准工资的百分之九十发给。解放战争时期参加革命工作的，按本人标准工资的百分之八十发给。中华人民共和国成立以后参加革命工作，工作年限满二十年的，按本人标准工资的百分之七十五发给；工作年限满十五年不满二十年的，按本人标准工资的百分之七十发给；工作年限满十年不满十五年的，按本人标准工资的百分之六十发给。退休费低于二十五元的，按二十五元发给。"

@[legal_source] def art4p4Source : SourceText where
  provision := ⟨.pending "sc_1978_resettle_cadres" "国务院关于安置老弱病残干部的暂行办法", "1978-05-24", 4, "4"⟩
  quotation := "因工致残退休，饮食起居需要人扶助的，按本人标准工资的百分之九十发给，还可以根据实际情况发给一定数额的护理费，护理费标准，一般不得超过一个普通工人的工资；饮食起居不需要人扶助的，按本人标准工资的百分之八十发给。同时具备两项以上的退休条件，应当按最高的标准发给。退休费低于三十五元的，按三十五元发给。"

/-- 第 4 条第 1 款区分退休年龄门槛的性别类别。 -/
@[legal_model, legal_non_action] inductive Sex where
  | male
  | female
  deriving DecidableEq, Repr

@[legal_model] def retirementSexes : LegalModel (List Sex) :=
  ⟨{ source := art4p1Source
     methods := [.literal]
     conclusion := "第 4 条第 1 款按男、女分别规定正常退休与病退年龄门槛。"
     scopeNote := "仅表达本条年龄条件中的性别区分。" },
   [.male, .female]⟩

@[legal_model] def retirementSexesMapping : LegalModel.EnumerationMapping retirementSexes :=
  { entries := [("男", [.male]), ("女", [.female])]
    termsPresent := by decide
    distinctTerms := by simp
    distinctValues := by decide
    complete := by decide }

/-- 第 4 条第 3 款区分退休费比例的三个参加革命工作时期。 -/
@[legal_model, legal_non_action] inductive ServiceEra where
  | antiJapaneseWar
  | liberationWar
  | postPRC
  deriving DecidableEq, Repr

@[legal_model] def serviceEras : LegalModel (List ServiceEra) :=
  ⟨{ source := art4p3Source
     methods := [.literal]
     conclusion := "第 4 条第 3 款按抗日战争时期、解放战争时期、中华人民共和国成立以后划分退休费基础比例。"
     scopeNote := "具体革命工作时期起止日按国家组织人事既有界定由外部核定。"
     externalFacts := ["参加革命工作所属历史时期。"] },
   [.antiJapaneseWar, .liberationWar, .postPRC]⟩

@[legal_model] def serviceErasMapping : LegalModel.EnumerationMapping serviceEras :=
  { entries :=
      [("抗日战争时期参加革命工作的", [.antiJapaneseWar]),
       ("解放战争时期参加革命工作的", [.liberationWar]),
       ("中华人民共和国成立以后参加革命工作", [.postPRC])]
    termsPresent := by decide
    distinctTerms := by simp
    distinctValues := by decide
    complete := by decide }

/-- 用于判定第 4、6 条退休与退职资格及待遇的干部基本事实档案（金额单位：分）。 -/
@[legal_model] structure CadreProfile where
  sex : Sex
  age : Nat
  serviceYears : Nat
  era : ServiceEra
  certifiedIncapacitated : Bool
  workInjuryDisabled : Bool
  needsDailyAssistance : Bool
  standardWageFen : Nat
  deriving DecidableEq

/-- 第 4 条第 1 款第(一)项：正常年龄退休条件。 -/
@[legal_model] def eligibleArt4Item1 (p : CadreProfile) : Bool :=
  let ageOk := match p.sex with
    | .male => decide (60 ≤ p.age)
    | .female => decide (55 ≤ p.age)
  ageOk && decide (10 ≤ p.serviceYears)

/-- 第 4 条第 1 款第(二)项：提前病退条件。 -/
@[legal_model] def eligibleArt4Item2 (p : CadreProfile) : Bool :=
  let ageOk := match p.sex with
    | .male => decide (50 ≤ p.age)
    | .female => decide (45 ≤ p.age)
  ageOk && decide (10 ≤ p.serviceYears) && p.certifiedIncapacitated

/-- 第 4 条第 1 款第(三)项：因工致残完全丧失工作能力退休条件（无年龄与工龄门槛）。 -/
@[legal_model] def eligibleArt4Item3 (p : CadreProfile) : Bool :=
  p.workInjuryDisabled && p.certifiedIncapacitated

/-- 第 4 条第 1 款退休总资格：符合三项条件之一即可退休。 -/
@[legal_model] def eligibleForRetirement (p : CadreProfile) : Bool :=
  eligibleArt4Item1 p || eligibleArt4Item2 p || eligibleArt4Item3 p

@[legal_model] def retirementEligibilityBinding :=
  LegalModel.mk
    { source := art4p1Source
      methods := [.literal]
      conclusion := "符合正常年龄+十年工龄、病退年龄+十年工龄+医院证明完全丧失工作能力、或因工致残+医院证明完全丧失工作能力三项之一，即具备退休条件。"
      scopeNote := "仅限第 15 条第 1 款直接适用干部；审批程序另依第 13 条。"
      externalFacts := ["周岁年龄、参加革命工作年限、医院证明完全丧失工作能力与因工致残认定。"] }
    (eligibleArt4Item1, eligibleArt4Item2, eligibleArt4Item3, eligibleForRetirement)

/-- 第 4 条第 3 款普通/病退基础退休费百分比；建国后不满 10 年返回 none（防越界）。 -/
@[legal_model] def standardRatePercent (era : ServiceEra) (serviceYears : Nat) : Option Nat :=
  match era with
  | .antiJapaneseWar => some 90
  | .liberationWar => some 80
  | .postPRC =>
      if 20 ≤ serviceYears then some 75
      else if 15 ≤ serviceYears then some 70
      else if 10 ≤ serviceYears then some 60
      else none

/-- 第 4 条第 3 款普通/病退月退休费（单位：分），含 25 元（2500 分）最低保障。 -/
@[legal_model] def standardPensionFen (p : CadreProfile) : Option Nat :=
  if eligibleArt4Item1 p || eligibleArt4Item2 p then
    (standardRatePercent p.era p.serviceYears).map fun rate =>
      max (p.standardWageFen * rate / 100) 2500
  else
    none

@[legal_model] def standardPensionBinding :=
  LegalModel.mk
    { source := art4p3Source
      methods := [.literal]
      conclusion := "符合第 4 条第(一)(二)项条件者，按参加革命工作时期与建国后工龄档次计发 90%/80%/75%/70%/60%，低于 2500 分按 2500 分发给。"
      scopeNote := "金额以分计，百分比乘法向下取整；未含第 5 条荣誉加发。"
      assumptions := ["标准工资百分比乘除采用整数分向下取整（wage * rate / 100）。"]
      externalFacts := ["本人标准工资、参加革命工作时期及工作年限。"] }
    (standardRatePercent, standardPensionFen)

/-- 第 4 条第 4 款因工致残退休费百分比：需扶助 90%，不需扶助 80%。 -/
@[legal_model] def workInjuryRatePercent (needsAssistance : Bool) : Nat :=
  if needsAssistance then 90 else 80

/-- 第 4 条第 4 款因工致残月退休费（单位：分，不含另行酌定护理费），含 35 元（3500 分）最低保障。 -/
@[legal_model] def workInjuryPensionFen (p : CadreProfile) : Option Nat :=
  if eligibleArt4Item3 p then
    some (max (p.standardWageFen * workInjuryRatePercent p.needsDailyAssistance / 100) 3500)
  else
    none

/-- 就高原则读法一（按实发金额就高）：同时具备普通/病退与因工致残条件时，比较含各自保底后的实发月退休费并取较高值。 -/
@[legal_model] def finalAmountPensionFen (p : CadreProfile) : Option Nat :=
  match standardPensionFen p, workInjuryPensionFen p with
  | some s, some w => some (max s w)
  | some s, none => some s
  | none, some w => some w
  | none, none => none

/-- 就高原则读法二（先按比例就高）：同时具备两项条件时，若普通/病退比例严格高于因工致残比例，则适用普通/病退口径（含 25 元保底），否则适用因工致残口径（含 35 元保底）。 -/
@[legal_model] def rateFirstPensionFen (p : CadreProfile) : Option Nat :=
  match standardPensionFen p, workInjuryPensionFen p with
  | some s, some w =>
      match standardRatePercent p.era p.serviceYears with
      | some sr =>
          if workInjuryRatePercent p.needsDailyAssistance < sr then some s else some w
      | none => some w
  | some s, none => some s
  | none, some w => some w
  | none, none => none

@[legal_model] def workInjuryAndDualRuleBinding :=
  LegalModel.mk
    { source := art4p4Source
      methods := [.literal, .systematic]
      conclusion := "因工致残退休按 90%/80% 计发且保底 3500 分；同时具备两项以上退休条件按最高标准发给，并列建模『按含保底实发金额就高』与『先按比例就高』两种读法。"
      scopeNote := "护理费因原文『根据实际情况发给一定数额，一般不得超过一个普通工人的工资』具裁量性，不计入固定月退休费。"
      supporting := [⟨art4p3Source, .relatedProvision, "普通/病退比例阶梯与 2500 分最低保障。"⟩]
      assumptions := ["标准工资百分比乘除采用整数分向下取整（wage * rate / 100）。"]
      externalFacts := ["因工致残认定、饮食起居是否需要人扶助及本人标准工资。"] }
    (workInjuryRatePercent, workInjuryPensionFen, finalAmountPensionFen, rateFirstPensionFen)

/-- 第 4 条第 3 款普通/病退有输出时必不低于 2500 分（25 元）。 -/
theorem standardPension_ge_floor (p : CadreProfile) (amt : Nat)
    (h : standardPensionFen p = some amt) :
    2500 ≤ amt := by
  unfold standardPensionFen at h
  split at h
  · cases hr : standardRatePercent p.era p.serviceYears with
    | none => simp [hr] at h
    | some rate =>
      simp [hr] at h
      subst h
      exact Nat.le_max_right _ _
  · cases h

/-- 第 4 条第 4 款因工致残退休有输出时必不低于 3500 分（35 元）。 -/
theorem workInjuryPension_ge_floor (p : CadreProfile) (amt : Nat)
    (h : workInjuryPensionFen p = some amt) :
    3500 ≤ amt := by
  unfold workInjuryPensionFen at h
  split at h
  · simp at h
    subst h
    exact Nat.le_max_right _ _
  · cases h

/-- 建国后参加革命工作且满足第 4 条第(一)(二)项 10 年门槛时，退休费比例随工龄单调不减。 -/
theorem postPRC_rate_monotone (y1 y2 r1 r2 : Nat)
    (hle : y1 ≤ y2)
    (h1 : standardRatePercent .postPRC y1 = some r1)
    (h2 : standardRatePercent .postPRC y2 = some r2) :
    r1 ≤ r2 := by
  by_cases h1_20 : 20 ≤ y1 <;> by_cases h1_15 : 15 ≤ y1 <;> by_cases h1_10 : 10 ≤ y1 <;>
    by_cases h2_20 : 20 ≤ y2 <;> by_cases h2_15 : 15 ≤ y2 <;> by_cases h2_10 : 10 ≤ y2 <;>
    simp_all [standardRatePercent] <;> omega

/-- 就高原则两种读法分歧反例：抗战老干部（90%、25 元保底）兼因工致残不需扶助（80%、35 元保底），
标准工资 3000 分（30 元）时，按实发金额就高得 3500 分，先按比例就高仅得 2700 分。 -/
theorem dual_qualification_readings_disagree :
    let p : CadreProfile :=
      { sex := .male, age := 60, serviceYears := 35, era := .antiJapaneseWar,
        certifiedIncapacitated := true, workInjuryDisabled := true,
        needsDailyAssistance := false, standardWageFen := 3000 }
    finalAmountPensionFen p = some 3500 ∧ rateFirstPensionFen p = some 2700 := by
  decide

/-- 精确刻画上述双资格情形的分歧边界：当且仅当标准工资 ≤ 3888 分时，两读法输出不同。 -/
theorem dual_qualification_gap_iff (wageFen : Nat) :
    let p : CadreProfile :=
      { sex := .male, age := 60, serviceYears := 35, era := .antiJapaneseWar,
        certifiedIncapacitated := true, workInjuryDisabled := true,
        needsDailyAssistance := false, standardWageFen := wageFen }
    finalAmountPensionFen p ≠ rateFirstPensionFen p ↔ wageFen ≤ 3888 := by
  dsimp only [finalAmountPensionFen, rateFirstPensionFen, standardPensionFen,
    workInjuryPensionFen, eligibleArt4Item1, eligibleArt4Item2, eligibleArt4Item3,
    standardRatePercent, workInjuryRatePercent]
  simp
  omega

/-- 普通退休只要求达到相应周岁门槛并参加革命工作满十年。 -/
theorem eligibleArt4Item1_iff (p : CadreProfile) :
    eligibleArt4Item1 p = true ↔
      ((p.sex = .male ∧ 60 ≤ p.age) ∨ (p.sex = .female ∧ 55 ≤ p.age)) ∧
        10 ≤ p.serviceYears := by
  cases h : p.sex <;> simp [eligibleArt4Item1, h]

/-! ## 五、荣誉与特殊贡献加发 5%–15% 及原标准工资上限（第 5 条） -/

@[legal_source] def art5Source : SourceText where
  provision := ⟨.pending "sc_1978_resettle_cadres" "国务院关于安置老弱病残干部的暂行办法", "1978-05-24", 5, "1"⟩
  quotation := "获得全国劳动英雄、劳动模范称号，在退休时仍然保持其荣誉的干部；省、市、自治区革命委员会认为在新民主主义革命和社会主义革命、社会主义建设的各条战线上有特殊贡献的干部；部队军以上单位授予战斗英雄称号和认为对作战、军队建设有特殊贡献的转业、复员军人，在退休时仍然保持其荣誉的，其退休费可以酌情高于本办法所定标准的百分之五至百分之十五，但提高标准后的退休费，不得超过本人原标准工资。"

/-- 第 5 条法定加发幅度校验：须在 5% 至 15% 之间（含端点）。 -/
@[legal_model] def bonusRateValid (bonusPercent : Nat) : Bool :=
  decide (5 ≤ bonusPercent ∧ bonusPercent ≤ 15)

/-- 第 5 条读法一（保底优先）：假设按原标准工资计发率增加 bonusPercent 个百分点，先将所得比例封顶在 100%（不超过原标准工资比例），再适用第 4 条最低保障。 -/
@[legal_model] def applyBonusPreserveFloor (wageFen baseRatePercent floorFen bonusPercent : Nat) : Option Nat :=
  if bonusRateValid bonusPercent then
    let cappedRate := min (baseRatePercent + bonusPercent) 100
    some (max (wageFen * cappedRate / 100) floorFen)
  else
    none

/-- 第 5 条读法二（硬性原标准工资封顶）：同样假设按原标准工资计发率增加 bonusPercent 个百分点，在含第 4 条保底的金额上再直接取 `min _ wageFen`。 -/
@[legal_model] def applyBonusHardWageCap (wageFen baseRatePercent floorFen bonusPercent : Nat) : Option Nat :=
  if bonusRateValid bonusPercent then
    let raised := max (wageFen * (baseRatePercent + bonusPercent) / 100) floorFen
    some (min raised wageFen)
  else
    none

@[legal_model] def bonusRuleBinding :=
  LegalModel.mk
    { source := art5Source
      methods := [.literal, .systematic]
      conclusion := "符合荣誉或特殊贡献条件者，退休费可酌情提高 5%–15% 且不超过本人原标准工资；并列建模『保底优先』与『硬性按原标准工资封顶』两种读法。"
      scopeNote := "荣誉资格与是否保持荣誉须外部核定；本模型重点检验低工资情形下第 5 条封顶与第 4 条最低保障的衔接。"
      supporting := [⟨art4p3Source, .relatedProvision, "第 4 条 2500 分最低保障。"⟩,
                     ⟨art4p4Source, .relatedProvision, "第 4 条 3500 分最低保障。"⟩]
      assumptions := ["两种封顶读法均按原标准工资计发率加点（如 60% 加 10 个百分点得 70%）；是否应按原退休费相对增幅计算，留待法学复核。",
                      "标准工资百分比乘除采用整数分向下取整（wage * rate / 100）。"]
      externalFacts := ["是否获得并保持荣誉或被认定有特殊贡献，以及酌定提高的幅度。"] }
    (bonusRateValid, applyBonusPreserveFloor, applyBonusHardWageCap)

/-- 保底优先读法下，任意合法加发结果均不低于第 4 条最低保障，且当原标准工资 ≥ 保底额时不超过原标准工资。 -/
theorem art5_preserve_floor_bounds (wageFen baseRate floorFen bonus amt : Nat)
    (h : applyBonusPreserveFloor wageFen baseRate floorFen bonus = some amt) :
    floorFen ≤ amt ∧ (floorFen ≤ wageFen → amt ≤ wageFen) := by
  unfold applyBonusPreserveFloor at h
  split at h
  · simp at h
    subst h
    refine ⟨Nat.le_max_right _ _, fun hfw => ?_⟩
    apply Nat.max_le.mpr
    refine ⟨?_, hfw⟩
    have hcap : min (baseRate + bonus) 100 ≤ 100 := Nat.min_le_right _ _
    have hmul : wageFen * min (baseRate + bonus) 100 ≤ wageFen * 100 :=
      Nat.mul_le_mul_left wageFen hcap
    have hdiv : wageFen * min (baseRate + bonus) 100 / 100 ≤ wageFen * 100 / 100 :=
      Nat.div_le_div_right hmul
    simpa using hdiv
  · cases h

/-- 倒挂反例：若原标准工资 2000 分低于第 4 条 2500 分保底额，硬性按原标准工资封顶会把退休费从 2500 分压低至 2000 分。 -/
theorem art5_hard_cap_reduces_below_floor :
    applyBonusHardWageCap 2000 60 2500 10 = some 2000 ∧
      applyBonusPreserveFloor 2000 60 2500 10 = some 2500 := by
  decide

/-- 保底优先时，恰在加发幅度超出闭区间 [5, 15] 时拒绝计算。 -/
theorem applyBonusPreserveFloor_none_iff (wageFen baseRate floorFen bonus : Nat) :
    applyBonusPreserveFloor wageFen baseRate floorFen bonus = none ↔
      bonus < 5 ∨ 15 < bonus := by
  simp [applyBonusPreserveFloor, bonusRateValid] <;> omega

/-- 硬性封顶时，恰在加发幅度超出闭区间 [5, 15] 时拒绝计算。 -/
theorem applyBonusHardWageCap_none_iff (wageFen baseRate floorFen bonus : Nat) :
    applyBonusHardWageCap wageFen baseRate floorFen bonus = none ↔
      bonus < 5 ∨ 15 < bonus := by
  simp [applyBonusHardWageCap, bonusRateValid] <;> omega

/-! ## 六、退职条件与生活费（第 6 条）及与第 4 条二分关系 -/

@[legal_source] def art6Source : SourceText where
  provision := ⟨.pending "sc_1978_resettle_cadres" "国务院关于安置老弱病残干部的暂行办法", "1978-05-24", 6, "1"⟩
  quotation := "经过医院证明完全丧失工作能力，又不具备退休条件的干部，应当退职。退职后，按月发给相当于本人标准工资百分之四十的生活费，低于二十元的，按二十元发给。"

/-- 第 6 条退职条件：经过医院证明完全丧失工作能力，且不具备第 4 条退休条件。 -/
@[legal_model] def eligibleForResignation (p : CadreProfile) : Bool :=
  p.certifiedIncapacitated && !eligibleForRetirement p

/-- 第 6 条退职生活费（单位：分）：按本人标准工资 40% 计发，低于 20 元（2000 分）按 2000 分发给。 -/
@[legal_model] def resignationAllowanceFen (p : CadreProfile) : Option Nat :=
  if eligibleForResignation p then
    some (max (p.standardWageFen * 40 / 100) 2000)
  else
    none

@[legal_model] def resignationRuleBinding :=
  LegalModel.mk
    { source := art6Source
      methods := [.literal, .systematic]
      conclusion := "经医院证明完全丧失工作能力且不具备第 4 条退休条件者应当退职，按月发给 40% 标准工资且不低于 2000 分。"
      scopeNote := "依赖第 4 条退休条件之否定；审批程序另依第 13 条。"
      supporting := [⟨art4p1Source, .relatedProvision, "第 4 条第 1 款退休条件定义退职之否定边界。"⟩]
      assumptions := ["标准工资百分比乘除采用整数分向下取整（wage * 40 / 100）。"]
      externalFacts := ["医院证明完全丧失工作能力及本人标准工资。"] }
    (eligibleForResignation, resignationAllowanceFen)

/-- 完全丧失工作能力时，第 4 条退休与第 6 条退职构成严格互斥且完备的二分。 -/
theorem incapacitated_partition (p : CadreProfile) (h : p.certifiedIncapacitated = true) :
    eligibleForRetirement p = true ↔ eligibleForResignation p = false := by
  simp [eligibleForResignation, h]

/-- 退职生活费有输出时必不低于 2000 分（20 元）。 -/
theorem resignation_floor_ge_2000 (p : CadreProfile) (amt : Nat)
    (h : resignationAllowanceFen p = some amt) :
    2000 ≤ amt := by
  unfold resignationAllowanceFen at h
  split at h
  · simp at h
    subst h
    exact Nat.le_max_right _ _
  · cases h

/-! ## 七、易地安家补助费（第 8 条） -/

@[legal_source] def art8Source : SourceText where
  provision := ⟨.pending "sc_1978_resettle_cadres" "国务院关于安置老弱病残干部的暂行办法", "1978-05-24", 8, "1"⟩
  quotation := "离休、退休干部易地安家的，一般由原工作单位一次发给一百五十元的安家补助费，由大中城市到农村安家的，发给三百元。退职干部易地安家的，可以发给本人两个月的标准工资，作为安家补助费。"

/-- 第 8 条易地安家情形；就地安置不触发本条易地安家补助费。 -/
@[legal_model, legal_non_action] inductive ResettlementMove where
  | inPlace
  | generalRelocation
  | cityToRural
  deriving DecidableEq, Repr

attribute [legal_auxiliary "就地安置不在第八条易地安家补助费明列范围内，仅作未易地对照状态"] ResettlementMove.inPlace

@[legal_model] def relocationMoves : LegalModel (List ResettlementMove) :=
  ⟨{ source := art8Source
     methods := [.literal]
     conclusion := "第 8 条区分一般易地安家与由大中城市到农村安家两类易地情形。"
     scopeNote := "仅限易地安家补助费触发分类；具体大中城市与农村界定由外部核定。"
     externalFacts := ["原工作地与安置地性质（是否属大中城市到农村）。"] },
   [.generalRelocation, .cityToRural]⟩

@[legal_model] def relocationMovesMapping : LegalModel.EnumerationMapping relocationMoves :=
  { entries := [("易地安家", [.generalRelocation]), ("由大中城市到农村安家", [.cityToRural])]
    termsPresent := by decide
    distinctTerms := by simp
    distinctValues := by decide
    complete := by decide }

/-- 离休、退休干部易地安家补助费（单位：分）：一般 15000 分，大中城市到农村 30000 分，就地 0 分。 -/
@[legal_model] def retiredResettlementFen : ResettlementMove → Nat
  | .inPlace => 0
  | .generalRelocation => 15000
  | .cityToRural => 30000

/-- 退职干部易地安家补助费（单位：分）：易地可发本人两个月标准工资，就地 0 分。 -/
@[legal_model] def resignedResettlementFen (move : ResettlementMove) (standardWageFen : Nat) : Nat :=
  match move with
  | .inPlace => 0
  | .generalRelocation | .cityToRural => 2 * standardWageFen

@[legal_model] def resettlementAllowanceBinding :=
  LegalModel.mk
    { source := art8Source
      methods := [.literal]
      conclusion := "离休、退休干部易地安家按 15000 分或 30000 分定额计发；退职干部易地安家按本人两个月标准工资计发。"
      scopeNote := "退职干部原文为『可以发给』，此处计算法定参考数额，实际是否批准发给须另行核定。"
      externalFacts := ["是否易地安家、是否由大中城市到农村及本人标准工资。"] }
    (retiredResettlementFen, resignedResettlementFen)

/-- 退职干部标准工资高于 7500 分（75 元）时，其两个月标准工资安家补助费超过离退休一般易地定额（15000 分）；
高于 15000 分（150 元）时亦超过大中城市到农村定额（30000 分）。 -/
theorem resigned_resettlement_exceeds_retired_iff (wageFen : Nat) :
    (retiredResettlementFen .generalRelocation < resignedResettlementFen .generalRelocation wageFen ↔
        7500 < wageFen) ∧
    (retiredResettlementFen .cityToRural < resignedResettlementFen .cityToRural wageFen ↔
        15000 < wageFen) := by
  simp [retiredResettlementFen, resignedResettlementFen]
  omega

/-! ## 八、过渡条款与已退休解放战争干部 75% 断崖（第 16 条） -/

@[legal_source] def art16Source : SourceText where
  provision := ⟨.pending "sc_1978_resettle_cadres" "国务院关于安置老弱病残干部的暂行办法", "1978-05-24", 16, "1"⟩
  quotation := "本办法自发布之日起实行。过去有关规定与本办法不一致的，以本办法为准。已按有关规定办理了退休的干部，符合本办法所定离职休养条件的，可以改为离职休养；退休费标准低于本办法所定标准的，可以改按本办法规定的标准发给，但解放战争时期参加革命工作，工作年限不满二十年的，只按本人标准工资的百分之七十五发给。退休改为离休以及改变退休费标准后的差额部分，一律不予补发。已经担任荣誉职务的干部，不再重新安排。已经退职的干部，不再重新处理。"

/-- 第 16 条已退休干部改按本办法标准时的退休费百分比：解放战争时期且工龄不满 20 年仅按 75%，其余同第 4 条第 3 款。 -/
@[legal_model] def transitionalStandardRatePercent (era : ServiceEra) (serviceYears : Nat) : Option Nat :=
  match era with
  | .liberationWar => if serviceYears < 20 then some 75 else some 80
  | other => standardRatePercent other serviceYears

/-- 第 16 条差额不补发规则：此前差额一律为 0 分。 -/
@[legal_model] def transitionalBackPayFen (_priorDiffFen : Nat) : Nat := 0

@[legal_model] def transitionalRuleBinding :=
  LegalModel.mk
    { source := art16Source
      methods := [.literal, .systematic]
      conclusion := "已退休干部改按本办法调整标准时，解放战争时期参加革命工作且工龄不满 20 年者只按 75%（低于第 4 条新退休的 80%），且既往差额一律不予补发。"
      scopeNote := "仅刻画普通/病退比例调整与差额不补发，不涉及已任荣誉职务或已退职不再重新处理的个案事实认定。"
      supporting := [⟨art4p3Source, .relatedProvision, "第 4 条第 3 款解放战争时期新退休统一按 80% 计发。"⟩]
      externalFacts := ["干部是否系本办法发布前已办理退休，及其参加革命工作时期与工作年限。"] }
    (transitionalStandardRatePercent, transitionalBackPayFen)

/-- 新旧退休解放战争时期干部比例差异：工龄不满 20 年时新退休为 80%、已退休改按新标准为 75%；满 20 年均为 80%。 -/
theorem art16_liberation_war_rate_gap (serviceYears : Nat) :
    (serviceYears < 20 →
      standardRatePercent .liberationWar serviceYears = some 80 ∧
      transitionalStandardRatePercent .liberationWar serviceYears = some 75) ∧
    (20 ≤ serviceYears →
      standardRatePercent .liberationWar serviceYears = some 80 ∧
      transitionalStandardRatePercent .liberationWar serviceYears = some 80) := by
  refine ⟨fun hlt => ?_, fun hge => ?_⟩
  · simp [standardRatePercent, transitionalStandardRatePercent, hlt]
  · have hnot : ¬ serviceYears < 20 := Nat.not_lt.mpr hge
    simp [standardRatePercent, transitionalStandardRatePercent, hnot]

/-! ## 九、临界边界回归（匿名 example） -/

-- 第 15 条：直接适用与参照上限临界
example : directlyCovered .delegatedToCollective = true := by decide
example : directlyCovered .collectiveOwnCadre = false := by decide
example : collectiveBenefitAllowed 2500 2500 = true := by decide
example : collectiveBenefitAllowed 2501 2500 = false := by decide

-- 第 3 条：离职休养须同时具备丧失工作能力与群体资格
example : eligibleForLeave true (some .pre19370707Cadre) = true := by decide
example : eligibleForLeave false (some .pre19370707Cadre) = false := by decide
example : eligibleForLeave true none = false := by decide

-- 普通退休无需失能证明，年龄与参加革命工作年限须同时达标。
example : eligibleForRetirement ⟨.male, 60, 10, .postPRC, false, false, false, 5000⟩ = true := by decide
example : eligibleForRetirement ⟨.female, 55, 10, .postPRC, false, false, false, 5000⟩ = true := by decide
example : eligibleForRetirement ⟨.female, 54, 10, .postPRC, false, false, false, 5000⟩ = false := by decide
example : eligibleForRetirement ⟨.male, 60, 9, .postPRC, false, false, false, 5000⟩ = false := by decide

-- 第 4 条与第 6 条：男 49/50 岁、女 44/45 岁、工龄 9/10 年临界切换（退休 vs 退职）
example :
    let m49 : CadreProfile := ⟨.male, 49, 10, .postPRC, true, false, false, 5000⟩
    let m50 : CadreProfile := ⟨.male, 50, 10, .postPRC, true, false, false, 5000⟩
    eligibleForRetirement m49 = false ∧ resignationAllowanceFen m49 = some 2000 ∧
    eligibleForRetirement m50 = true ∧ standardPensionFen m50 = some 3000 := by decide

example :
    let f44 : CadreProfile := ⟨.female, 44, 10, .postPRC, true, false, false, 5000⟩
    let f45 : CadreProfile := ⟨.female, 45, 10, .postPRC, true, false, false, 5000⟩
    eligibleForRetirement f44 = false ∧ eligibleForRetirement f45 = true := by decide

example :
    let y9 : CadreProfile := ⟨.male, 50, 9, .postPRC, true, false, false, 5000⟩
    let y10 : CadreProfile := ⟨.male, 50, 10, .postPRC, true, false, false, 5000⟩
    eligibleForRetirement y9 = false ∧ resignationAllowanceFen y9 = some 2000 ∧
    eligibleForRetirement y10 = true ∧ standardPensionFen y10 = some 3000 := by decide

-- 第 4 条第 1 款(三)项：年轻短工龄因工致残直接退休，且保底 3500 分
example :
    let inj : CadreProfile := ⟨.male, 25, 1, .postPRC, true, true, false, 3000⟩
    eligibleForRetirement inj = true ∧ eligibleForResignation inj = false ∧
    workInjuryPensionFen inj = some 3500 := by decide

-- 第 4 条第 3 款：建国后工龄阶梯 14/15/19/20 年临界
example : standardRatePercent .postPRC 9 = none := by decide
example : standardRatePercent .postPRC 10 = some 60 := by decide
example : standardRatePercent .postPRC 14 = some 60 := by decide
example : standardRatePercent .postPRC 15 = some 70 := by decide
example : standardRatePercent .postPRC 19 = some 70 := by decide
example : standardRatePercent .postPRC 20 = some 75 := by decide

-- 第 4 条第 4 款：就高原则两读法在 3888 分与 3889 分的精确临界
example :
    let lo : CadreProfile := ⟨.male, 60, 35, .antiJapaneseWar, true, true, false, 3888⟩
    let hi : CadreProfile := ⟨.male, 60, 35, .antiJapaneseWar, true, true, false, 3889⟩
    finalAmountPensionFen lo = some 3500 ∧ rateFirstPensionFen lo = some 3499 ∧
    finalAmountPensionFen hi = some 3500 ∧ rateFirstPensionFen hi = some 3500 := by decide

-- 第 5 条：加发幅度 4/5/15/16 临界与 100% 封顶
example : bonusRateValid 4 = false ∧ bonusRateValid 5 = true ∧
    bonusRateValid 15 = true ∧ bonusRateValid 16 = false := by decide
example : applyBonusPreserveFloor 10000 90 2500 15 = some 10000 := by decide

example : applyBonusHardWageCap 10000 60 2500 16 = none := by decide
example : applyBonusPreserveFloor 10000 60 2500 4 = none := by decide

-- 计发率增加 10 个百分点与原退休费相对增加 10% 的同案对照。
example : applyBonusPreserveFloor 10000 60 2500 10 = some 7000 ∧
    applyBonusHardWageCap 10000 60 2500 10 = some 7000 ∧
    (10000 * 60 / 100) * 110 / 100 = 6600 := by decide

-- 第 8 条：安家补助费 7500/7501 分与 15000/15001 分临界
example : resignedResettlementFen .generalRelocation 7500 = 15000 ∧
    resignedResettlementFen .generalRelocation 7501 = 15002 := by decide
example : resignedResettlementFen .cityToRural 15000 = 30000 ∧
    resignedResettlementFen .cityToRural 15001 = 30002 := by decide

-- 第 16 条：解放战争时期 19 年与 20 年临界及差额不补发
example : transitionalStandardRatePercent .liberationWar 19 = some 75 ∧
    transitionalStandardRatePercent .liberationWar 20 = some 80 ∧
    transitionalBackPayFen 50000 = 0 := by decide

end CnLaw.Semantics.Administrative.ResettleCadres
