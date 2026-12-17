import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 中华人民共和国动物防疫法（2021年1月22日第二次修订，2021年5月1日施行）

全国人大常委会官方原文（主席令第六十九号）：
http://www.npc.gov.cn/npc/c2/c30834/202101/t20210122_309854.html
与仓库固定镜像 `lexifina/china-law@8cfb75cf`（`法律/动物防疫法`）逐字核对一致（`cn_05_027`）。

## 建模范围与阅读导航
1. **第29条第1、2款**：禁止屠宰、经营、运输的动物与禁止生产、经营、加工、贮藏、运输的动物产品（六类禁止事由），及第2款“因实施集中无害化处理需要暂存、运输并按照规定采取防疫措施”的法定例外。
2. **第51条**：屠宰、经营、运输的动物与科研、展示、演出、比赛等非食用性利用动物附有检疫证明，经营和运输的动物产品附有检疫证明和检疫标志。
3. **第97条第1、2款**：违反第29条的货值倍数与定额罚款分档（不足1万元：5万–15万元；满1万元：15倍–30倍，以精确整数分计）、末句“其中依法应当检疫而未检疫的，依照本法第一百条的规定处罚”之转致衔接，以及第2款五年从业禁止与构成犯罪终身禁止。
4. **第100条第1、2款**：第1款未附检疫证明/标志时，一般违法行为人（货值1倍以下）与货主以外承运人（运输费用3倍–5倍，情节严重5倍–10倍）之分流；第2款非食用性利用动物未附检疫证明（3千元–1万元固定罚款）。

## 口径约定与模型边界
- 金额统一采用精确整数“分”（`Nat`）：1 元 = 100 分，1 万元 = 1,000,000 分。
- 术语作用域严格限定于本法（参见第3条对“动物”“动物产品”的本法定义，不与《进出境动植物检疫法》第46条混用）；进出境动物、动物产品检疫依第2条第2款适用《进出境动植物检疫法》，实验动物特殊要求依第112条另查。
- **反隐藏冲突说明**：第29条第1款与第97条第1款覆盖动物产品的“生产、经营、加工、贮藏、运输”五类行为，而第51条与第100条第1款仅列动物产品的“经营和运输”两类行为。对“依法应当检疫而未检疫的动物产品”实施“生产、加工、贮藏”时，第97条第1款末句转致第100条存在两种竞争读法（全称转致落空 vs 限缩转致回落第97条前段重罚），本模块通过 `CnLaw.Kernel.Interpretation` 并列建模并严格证明分歧，不擅自添设法定原文之外的前提掩盖分歧。
- 第97条第1款在货值 999,999 分与 1,000,000 分（1 万元）处的下限 10 万元跃升按实证明，但仅刻画法定阶梯特征，不擅自宣称为已确认立法漏洞。
-/

namespace CnLaw.Semantics.Economic.AnimalEpidemic.QuarantineLiability

open CnLaw CnLaw.Organization CnLaw.Interpretation

/-! ## 一、法源原文（2021-01-22 修订公布，2021-05-01 施行） -/

@[legal_source] def sourceArt29p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_027", "2021-01-22", 29, "1"⟩
  quotation :=
    "禁止屠宰、经营、运输下列动物和生产、经营、加工、贮藏、运输下列动物产品：\n" ++
    "（一）封锁疫区内与所发生动物疫病有关的；\n" ++
    "（二）疫区内易感染的；\n" ++
    "（三）依法应当检疫而未经检疫或者检疫不合格的；\n" ++
    "（四）染疫或者疑似染疫的；\n" ++
    "（五）病死或者死因不明的；\n" ++
    "（六）其他不符合国务院农业农村主管部门有关动物防疫规定的。"

@[legal_source] def sourceArt29p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_027", "2021-01-22", 29, "2"⟩
  quotation := "因实施集中无害化处理需要暂存、运输动物和动物产品并按照规定采取防疫措施的，不适用前款规定。"

@[legal_source] def sourceArt51 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_027", "2021-01-22", 51, "1"⟩
  quotation := "屠宰、经营、运输的动物，以及用于科研、展示、演出和比赛等非食用性利用的动物，应当附有检疫证明；经营和运输的动物产品，应当附有检疫证明、检疫标志。"

@[legal_source] def sourceArt97p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_027", "2021-01-22", 97, "1"⟩
  quotation := "违反本法第二十九条规定，屠宰、经营、运输动物或者生产、经营、加工、贮藏、运输动物产品的，由县级以上地方人民政府农业农村主管部门责令改正、采取补救措施，没收违法所得、动物和动物产品，并处同类检疫合格动物、动物产品货值金额十五倍以上三十倍以下罚款；同类检疫合格动物、动物产品货值金额不足一万元的，并处五万元以上十五万元以下罚款；其中依法应当检疫而未检疫的，依照本法第一百条的规定处罚。"

@[legal_source] def sourceArt97p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_027", "2021-01-22", 97, "2"⟩
  quotation := "前款规定的违法行为人及其法定代表人（负责人）、直接负责的主管人员和其他直接责任人员，自处罚决定作出之日起五年内不得从事相关活动；构成犯罪的，终身不得从事屠宰、经营、运输动物或者生产、经营、加工、贮藏、运输动物产品等相关活动。"

@[legal_source] def sourceArt100p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_027", "2021-01-22", 100, "1"⟩
  quotation := "违反本法规定，屠宰、经营、运输的动物未附有检疫证明，经营和运输的动物产品未附有检疫证明、检疫标志的，由县级以上地方人民政府农业农村主管部门责令改正，处同类检疫合格动物、动物产品货值金额一倍以下罚款；对货主以外的承运人处运输费用三倍以上五倍以下罚款，情节严重的，处五倍以上十倍以下罚款。"

@[legal_source] def sourceArt100p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_027", "2021-01-22", 100, "2"⟩
  quotation := "违反本法规定，用于科研、展示、演出和比赛等非食用性利用的动物未附有检疫证明的，由县级以上地方人民政府农业农村主管部门责令改正，处三千元以上一万元以下罚款。"

/-! ## 二、本法限定作用域的法定分类类型 -/

/-- 本法第29、51、97、100条规制的客体类别（外延以本法第3条为准，不与《进出境动植物检疫法》混用）。 -/
@[legal_model, legal_non_action] inductive SubjectObject where
  | animal
  | animalProduct
  deriving DecidableEq, Repr

/-- 第29、51、97、100条涉及的流通与处置环节行为。 -/
@[legal_model, legal_action] inductive CirculationAct where
  | slaughter
  | trade
  | transport
  | produce
  | process
  | store
  deriving DecidableEq, Repr

/-- 第29条第1款（一）至（六）项禁止流通事由；将第（三）项拆分为“未经检疫”与“检疫不合格”两支，以忠实承接第97条第1款末句对“依法应当检疫而未检疫”的单独转致。 -/
@[legal_model, legal_non_action] inductive ProhibitedGround where
  | lockdownZoneRelated
  | epidemicZoneSusceptible
  | unquarantined
  | failedQuarantine
  | infectedOrSuspected
  | deadOrUnknownCause
  | otherNonCompliant
  deriving DecidableEq, Repr

/-- 第51条与第100条第2款明列的非食用性利用动物情形，保留开放兜底“等非食用性利用”供外部核定。 -/
@[legal_model, legal_non_action] inductive NonEdibleUse where
  | research
  | exhibition
  | performance
  | competition
  | otherNonEdible
  deriving DecidableEq, Repr

/-- 第51条与第100条第1款要求的检疫凭证与标志。 -/
@[legal_model, legal_non_action] inductive QuarantineCredential where
  | certificate
  | mark
  deriving DecidableEq, Repr

/-- 整数“分”表示的闭区间罚款额度 `[minFen, maxFen]`。 -/
@[legal_model] structure FineBand where
  minFen : Nat
  maxFen : Nat
  deriving DecidableEq, Repr

/-! ## 三、第29条：禁止流通行为与集中无害化处理例外 -/

/-- 第29条第1款各客体对应的禁止行为范围：动物为屠宰、经营、运输；动物产品为生产、经营、加工、贮藏、运输。 -/
@[legal_model] def art29CoveredAct : SubjectObject → CirculationAct → Bool
  | .animal, .slaughter | .animal, .trade | .animal, .transport => true
  | .animalProduct, .produce | .animalProduct, .trade | .animalProduct, .process
  | .animalProduct, .store | .animalProduct, .transport => true
  | _, _ => false

/-- 第2款的行为要件。贮藏是否同时属于暂存须独立核定，运输不受该事实影响。 -/
@[legal_model] def art29ExceptionAct (act : CirculationAct) (isTemporary : FactStatus) : FactStatus :=
  match act with
  | .store => isTemporary
  | .transport => .established
  | _ => .negated

/-- 暂存或运输、集中无害化处理需要、规定防疫措施三者须同时成立。任一已否定即排除例外，否则有未核定项则待定。 -/
@[legal_model] def art29p2Exempted (act : CirculationAct)
    (isTemporary forCentralizedDisposal epidemicMeasuresTaken : FactStatus) : FactStatus :=
  FactStatus.all [art29ExceptionAct act isTemporary, forCentralizedDisposal, epidemicMeasuresTaken]

/-- 第29条禁止流通义务的违反判定：属于第1款客体-行为组合、存在法定禁止事由且不适用第2款例外。
动物产品贮藏始终用 `.store`，另以 `isTemporary` 表示该次贮藏是否属于暂存。 -/
@[legal_model] def art29ProhibitionBreach (obj : SubjectObject) (act : CirculationAct)
    (_ground : ProhibitedGround) (groundHolds isTemporary forCentralizedDisposal epidemicMeasuresTaken : FactStatus) :
    FactStatus :=
  FactStatus.all
    [ .ofBool (art29CoveredAct obj act)
    , groundHolds
    , (art29p2Exempted act isTemporary forCentralizedDisposal epidemicMeasuresTaken).not ]

@[legal_model] def art29ProhibitionModel :
    LegalModel (SubjectObject → CirculationAct → ProhibitedGround → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := sourceArt29p1
     methods := [.literal, .systematic]
     conclusion := "第29条第1款按动物与动物产品分别限定禁止行为，第2款仅对因集中无害化处理需要且采取规定防疫措施的暂存、运输豁免适用前款。"
     scopeNote := "仅判定中华人民共和国领域内本法第29条的禁止流通义务；进出境检疫与实验动物特殊要求另依第2条第2款、第112条核查。"
     supporting := [⟨sourceArt29p2, .relatedProvision, "同版第29条第2款集中无害化处理例外。"⟩]
     externalFacts :=
       [ "客体依本法第3条核定为动物或动物产品。"
       , "对应第29条第1款某项禁止事由是否成立。"
       , "贮藏是否属于暂存、是否因实施集中无害化处理需要及是否按规定采取防疫措施。" ] },
   art29ProhibitionBreach⟩

@[legal_model] def art29ProhibitedPairs : LegalModel (List (SubjectObject × CirculationAct)) :=
  ⟨{ source := sourceArt29p1
     methods := [.literal]
     conclusion := "第29条第1款明列动物3项行为与动物产品5项行为。"
     scopeNote := "组合明列保留客体与行为配对，不把动物产品专有环节扩及活体动物。" },
   [ (.animal, .slaughter), (.animal, .trade), (.animal, .transport)
   , (.animalProduct, .produce), (.animalProduct, .trade), (.animalProduct, .process)
   , (.animalProduct, .store), (.animalProduct, .transport) ]⟩

@[legal_model] def art29ProhibitedPairsMapping : LegalModel.EnumerationMapping art29ProhibitedPairs :=
  { entries :=
      [ ("屠宰、经营、运输下列动物", [(.animal, .slaughter), (.animal, .trade), (.animal, .transport)])
      , ("生产、经营、加工、贮藏、运输下列动物产品",
          [(.animalProduct, .produce), (.animalProduct, .trade), (.animalProduct, .process),
           (.animalProduct, .store), (.animalProduct, .transport)]) ]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model, legal_action] inductive Art29ExceptionActivity where
  | temporaryStore
  | transport
  deriving DecidableEq, Repr

@[legal_model] def art29ExceptionPairs : LegalModel (List (SubjectObject × Art29ExceptionActivity)) :=
  ⟨{ source := sourceArt29p2
     methods := [.literal]
     conclusion := "第29条第2款例外仅明列动物和动物产品的暂存、运输两类行为。"
     scopeNote := "是否符合集中无害化处理需要及防疫措施须另行核定。" },
   [ (.animal, .temporaryStore), (.animal, .transport)
   , (.animalProduct, .temporaryStore), (.animalProduct, .transport) ]⟩

@[legal_model] def art29ExceptionPairsMapping : LegalModel.EnumerationMapping art29ExceptionPairs :=
  { entries :=
      [ ("暂存、运输动物和动物产品",
          [ (.animal, .temporaryStore), (.animal, .transport)
          , (.animalProduct, .temporaryStore), (.animalProduct, .transport) ]) ]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def art29ProhibitedGrounds : LegalModel (List ProhibitedGround) :=
  ⟨{ source := sourceArt29p1
     methods := [.literal]
     conclusion := "第29条第1款列举六项禁止事由，其中第（三）项包含未经检疫与检疫不合格两类情形。"
     scopeNote := "第（六）项兜底情形须查国务院农业农村主管部门有关动物防疫规定。" },
   [ .lockdownZoneRelated, .epidemicZoneSusceptible, .unquarantined, .failedQuarantine
   , .infectedOrSuspected, .deadOrUnknownCause, .otherNonCompliant ]⟩

@[legal_model] def art29ProhibitedGroundsMapping : LegalModel.EnumerationMapping art29ProhibitedGrounds :=
  { entries :=
      [ ("封锁疫区内与所发生动物疫病有关的", [.lockdownZoneRelated])
      , ("疫区内易感染的", [.epidemicZoneSusceptible])
      , ("依法应当检疫而未经检疫", [.unquarantined])
      , ("检疫不合格的", [.failedQuarantine])
      , ("染疫或者疑似染疫的", [.infectedOrSuspected])
      , ("病死或者死因不明的", [.deadOrUnknownCause])
      , ("其他不符合国务院农业农村主管部门有关动物防疫规定的", [.otherNonCompliant]) ]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 全称刻画第29条禁止流通义务成立的充要条件。 -/
theorem art29_prohibition_iff (obj : SubjectObject) (act : CirculationAct)
    (g : ProhibitedGround) (gh temp disp meas : FactStatus) :
    art29ProhibitionModel.expected obj act g gh temp disp meas = .established ↔
      art29CoveredAct obj act = true ∧ gh = .established ∧
        (art29ExceptionAct act temp = .negated ∨ disp = .negated ∨ meas = .negated) := by
  change art29ProhibitionBreach obj act g gh temp disp meas = .established ↔ _
  unfold art29ProhibitionBreach art29p2Exempted
  cases art29CoveredAct obj act <;> cases art29ExceptionAct act temp <;> cases gh <;> cases disp <;> cases meas <;> decide

/-- 第29条第2款不能豁免屠宰、经营、生产、加工；运输环节在防疫措施未核定时不得直接认定违法。 -/
theorem art29_exception_only_temp_store_or_transport (g : ProhibitedGround) :
    (∀ temp disp meas, art29ProhibitionModel.expected .animal .slaughter g .established temp disp meas = .established) ∧
    (∀ temp disp meas, art29ProhibitionModel.expected .animalProduct .produce g .established temp disp meas = .established) ∧
    art29ProhibitionModel.expected .animal .transport g .established .undetermined .established .established = .negated ∧
    art29ProhibitionModel.expected .animal .transport g .established .undetermined .established .undetermined = .undetermined := by
  refine ⟨?_, ?_, rfl, rfl⟩
  · intro temp disp meas; cases disp <;> cases meas <;> rfl
  · intro temp disp meas; cases disp <;> cases meas <;> rfl

/-- 动物产品贮藏的禁止事由已成立时，违反判定恰为三个例外要件合取的否定。 -/
theorem art29_product_storage_breach (g : ProhibitedGround) (temp disp meas : FactStatus) :
    art29ProhibitionModel.expected .animalProduct .store g .established temp disp meas =
      (FactStatus.all [temp, disp, meas]).not := by
  cases temp <;> cases disp <;> cases meas <;> rfl

/-! ## 四、第51条：检疫证明与检疫标志附随义务 -/

/-- 第51条商业流通环节要求附具的检疫凭证/标志清单：动物为屠宰、经营、运输附检疫证明；动物产品为经营、运输附检疫证明及检疫标志；动物产品的生产、加工、贮藏未列入本条。 -/
@[legal_model] def art51CommercialCredentials : SubjectObject → CirculationAct → List QuarantineCredential
  | .animal, .slaughter | .animal, .trade | .animal, .transport => [.certificate]
  | .animalProduct, .trade | .animalProduct, .transport => [.certificate, .mark]
  | _, _ => []

/-- 第51条非食用性利用动物的检疫证明要求。 -/
@[legal_model] def art51NonEdibleCredentials : NonEdibleUse → List QuarantineCredential
  | _ => [.certificate]

@[legal_model] def art51CommercialDutyModel :
    LegalModel (SubjectObject → CirculationAct → List QuarantineCredential) :=
  ⟨{ source := sourceArt51
     methods := [.literal]
     conclusion := "屠宰、经营、运输的动物须附检疫证明；经营和运输的动物产品须同时附检疫证明与检疫标志；本条未列动物产品的生产、加工、贮藏。"
     scopeNote := "仅判定第51条明列的附证/附标义务，不替代第49条检疫申报程序或检疫标志具体样式规范。"
     externalFacts := ["实际所处环节（屠宰、经营、运输等）及是否已依法附具相应有效检疫证明、检疫标志。"] },
   art51CommercialCredentials⟩

@[legal_model] def art51NonEdibleDutyModel :
    LegalModel (NonEdibleUse → List QuarantineCredential) :=
  ⟨{ source := sourceArt51
     methods := [.literal]
     conclusion := "用于科研、展示、演出和比赛等非食用性利用的动物，应当附有检疫证明。"
     scopeNote := "“等非食用性利用”为开放列举，个案是否属于其他非食用性利用须由外部法源与事实核定。"
     externalFacts := ["动物具体用途是否属于科研、展示、演出、比赛或其他法定非食用性利用。"] },
   art51NonEdibleCredentials⟩

@[legal_model] def art51CommercialPairs : LegalModel (List (SubjectObject × CirculationAct)) :=
  ⟨{ source := sourceArt51
     methods := [.literal]
     conclusion := "第51条商业流通覆盖动物屠宰/经营/运输与动物产品经营/运输。"
     scopeNote := "不扩及本条未列之动物产品生产、加工、贮藏。" },
   [ (.animal, .slaughter), (.animal, .trade), (.animal, .transport)
   , (.animalProduct, .trade), (.animalProduct, .transport) ]⟩

@[legal_model] def art51CommercialPairsMapping : LegalModel.EnumerationMapping art51CommercialPairs :=
  { entries :=
      [ ("屠宰、经营、运输的动物", [(.animal, .slaughter), (.animal, .trade), (.animal, .transport)])
      , ("经营和运输的动物产品", [(.animalProduct, .trade), (.animalProduct, .transport)]) ]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def art51NonEdibleUses : LegalModel (List NonEdibleUse) :=
  ⟨{ source := sourceArt51
     methods := [.literal]
     conclusion := "第51条列举科研、展示、演出、比赛四类典型非食用性利用并附“等非食用性利用”。"
     scopeNote := "开放兜底“等非食用性利用”不自动扩张，须依外部规范核定。" },
   [.research, .exhibition, .performance, .competition, .otherNonEdible]⟩

@[legal_model] def art51NonEdibleUsesMapping : LegalModel.EnumerationMapping art51NonEdibleUses :=
  { entries :=
      [ ("科研", [.research])
      , ("展示", [.exhibition])
      , ("演出", [.performance])
      , ("比赛", [.competition])
      , ("等非食用性利用", [.otherNonEdible]) ]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def art51AnimalCredentials : LegalModel (List QuarantineCredential) :=
  ⟨{ source := sourceArt51
     methods := [.literal]
     conclusion := "动物环节仅要求附有检疫证明。"
     scopeNote := "仅限第51条文本要求。" },
   [.certificate]⟩

@[legal_model] def art51AnimalCredentialsMapping : LegalModel.EnumerationMapping art51AnimalCredentials :=
  { entries := [("应当附有检疫证明", [.certificate])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def art51ProductCredentials : LegalModel (List QuarantineCredential) :=
  ⟨{ source := sourceArt51
     methods := [.literal]
     conclusion := "经营和运输的动物产品须同时附有检疫证明与检疫标志。"
     scopeNote := "缺少其中任一项均不满足本条要求。" },
   [.certificate, .mark]⟩

@[legal_model] def art51ProductCredentialsMapping : LegalModel.EnumerationMapping art51ProductCredentials :=
  { entries :=
      [ ("检疫证明", [.certificate])
      , ("检疫标志", [.mark]) ]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第51条精确区分动物与动物产品的检疫凭证要求，且不涵盖动物产品的生产、加工、贮藏。 -/
theorem art51_commercial_credentials_iff (obj : SubjectObject) (act : CirculationAct) :
    (art51CommercialDutyModel.expected obj act = [.certificate] ↔
      obj = .animal ∧ (act = .slaughter ∨ act = .trade ∨ act = .transport)) ∧
    (art51CommercialDutyModel.expected obj act = [.certificate, .mark] ↔
      obj = .animalProduct ∧ (act = .trade ∨ act = .transport)) ∧
    (obj = .animalProduct → (act = .produce ∨ act = .process ∨ act = .store) →
      art51CommercialDutyModel.expected obj act = []) := by
  cases obj <;> cases act <;> decide

/-- 第51条非食用性利用动物一律要求附有检疫证明。 -/
theorem art51_non_edible_requires_certificate (u : NonEdibleUse) :
    art51NonEdibleDutyModel.expected u = [.certificate] := by
  cases u <;> rfl

/-! ## 五、第97条与第100条第1款的转致衔接及竞争解释分歧 -/

/-- 第100条第1款覆盖的商业流通客体与行为（仅动物屠宰/经营/运输，与动物产品经营/运输）。 -/
@[legal_model] def art100p1CoveredAct : SubjectObject → CirculationAct → Bool
  | .animal, .slaughter | .animal, .trade | .animal, .transport => true
  | .animalProduct, .trade | .animalProduct, .transport => true
  | _, _ => false

@[legal_model] def art100CommercialPairs : LegalModel (List (SubjectObject × CirculationAct)) :=
  ⟨{ source := sourceArt100p1
     methods := [.literal]
     conclusion := "第100条第1款仅列屠宰、经营、运输的动物及经营和运输的动物产品。"
     scopeNote := "未列动物产品的生产、加工、贮藏，由此与第97条第1款末句转致形成解释分歧空间。" },
   [ (.animal, .slaughter), (.animal, .trade), (.animal, .transport)
   , (.animalProduct, .trade), (.animalProduct, .transport) ]⟩

@[legal_model] def art100CommercialPairsMapping : LegalModel.EnumerationMapping art100CommercialPairs :=
  { entries :=
      [ ("屠宰、经营、运输的动物", [(.animal, .slaughter), (.animal, .trade), (.animal, .transport)])
      , ("经营和运输的动物产品", [(.animalProduct, .trade), (.animalProduct, .transport)]) ]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 表达第97条第1款末句“其中依法应当检疫而未检疫的，依照本法第一百条的规定处罚”对动物产品生产、加工、贮藏环节的两种竞争解释模式。 -/
@[legal_auxiliary "表达第97条第1款与第100条第1款转致衔接的两种竞争法学解释模式，非制定法明列枚举"]
inductive ReferralMode where
  | literalReferral
  | narrowReferralFallback
  deriving DecidableEq, Repr

/-- 第97条第1款处罚分流结果。法定结果与技术/分析状态分开标记。 -/
@[legal_model, legal_non_action] inductive Art97Outcome where
  | art97Heavy
  | referredToArt100
  | exemptedByArt29p2
  | referralGap
  | notTriggered
  | pending
  deriving DecidableEq, Repr

attribute [legal_auxiliary "分析状态：全称转致至第100条后因行为未列入第100条第1款而产生的处罚落空"] Art97Outcome.referralGap
attribute [legal_auxiliary "技术状态：不构成第29条禁止流通行为"] Art97Outcome.notTriggered
attribute [legal_auxiliary "技术状态：相关禁止事由或豁免事实尚未核定"] Art97Outcome.pending

/-- 在选定转致解释模式下，判定违反第29条情形进入第97条第1款重罚、转致第100条、转致落空、豁免、未触发或待定。 -/
@[legal_model] def evalArt97Route (mode : ReferralMode)
    (obj : SubjectObject) (act : CirculationAct) (ground : ProhibitedGround)
    (groundHolds isTemporary forCentralizedDisposal epidemicMeasuresTaken : FactStatus) : Art97Outcome :=
  if art29CoveredAct obj act = false then
    .notTriggered
  else
    match art29p2Exempted act isTemporary forCentralizedDisposal epidemicMeasuresTaken with
    | .established => .exemptedByArt29p2
    | .undetermined =>
      match groundHolds with
      | .negated => .notTriggered
      | _ => .pending
    | .negated =>
      match groundHolds with
      | .negated => .notTriggered
      | .undetermined => .pending
      | .established =>
        match ground with
        | .unquarantined =>
          if art100p1CoveredAct obj act then
            .referredToArt100
          else
            match mode with
            | .literalReferral => .referralGap
            | .narrowReferralFallback => .art97Heavy
        | _ => .art97Heavy

@[legal_model] def art97RouteModel :
    LegalModel (ReferralMode → SubjectObject → CirculationAct → ProhibitedGround →
      FactStatus → FactStatus → FactStatus → FactStatus → Art97Outcome) :=
  ⟨{ source := sourceArt97p1
     methods := [.literal, .systematic]
     conclusion := "第97条第1款对第29条违禁行为原则上科处重罚，仅将“依法应当检疫而未检疫”（不含检疫不合格）转致第100条；就未检疫动物产品的生产、加工、贮藏，全称文义转致与限缩转致回落前段产生实质分歧。"
     scopeNote := "仅刻画第29、97、100条文本分流结构，不替代立法解释、有权行政解释或个案行政裁量；《动物检疫管理办法》（农业农村部令2022年第7号，2022-12-01施行）第50条未就该转致分歧作出专门澄清。"
     supporting :=
       [ ⟨sourceArt29p1, .relatedProvision, "第29条第1款禁止行为与六类事由。"⟩
       , ⟨sourceArt29p2, .relatedProvision, "第29条第2款集中无害化处理例外。"⟩
       , ⟨sourceArt100p1, .relatedProvision, "第100条第1款仅明列动物屠宰/经营/运输及动物产品经营/运输。"⟩ ]
     externalFacts :=
       [ "行为是否构成第29条第1款禁止事由及是否满足第29条第2款例外。"
       , "未检疫动物产品生产/加工/贮藏应采全称转致抑或限缩回落前段，尚待法学与实务复核。" ] },
   evalArt97Route⟩

@[legal_model] def art97StatutoryOutcomes : LegalModel (List Art97Outcome) :=
  ⟨{ source := sourceArt97p1
     methods := [.literal, .systematic]
     conclusion := "第97条第1款与第29条第2款明示的三类规范归属：第97条重罚、转致第100条、适用第29条第2款豁免。"
     scopeNote := "技术/分析状态 referralGap、notTriggered、pending 不属于条文明列结果。"
     supporting := [⟨sourceArt29p2, .relatedProvision, "不适用前款规定的法定豁免。"⟩] },
   [.art97Heavy, .referredToArt100, .exemptedByArt29p2]⟩

@[legal_model] def art97StatutoryOutcomesMapping : LegalModel.EnumerationMapping art97StatutoryOutcomes :=
  { entries :=
      [ ("并处同类检疫合格动物、动物产品货值金额十五倍以上三十倍以下罚款", [.art97Heavy])
      , ("依照本法第一百条的规定处罚", [.referredToArt100])
      , ("不适用前款规定", [.exemptedByArt29p2]) ]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 用于 `CnLaw.Kernel.Interpretation` 并列检验的最小分流事实载体（已核定违反第29条且不适用第2款例外）。 -/
@[legal_model] structure ReferralCase where
  obj : SubjectObject
  act : CirculationAct
  ground : ProhibitedGround
  deriving DecidableEq, Repr

/-- 候选解释一（全称文义转致）：凡属未检疫情形均退出第97条第1款前段重罚而转致第100条。 -/
@[legal_model] def literalReferralCandidate : Candidate ReferralCase where
  id := "cn_05_027_art97p1_literal_referral"
  provisionId := "cn_05_027#art97p1"
  methods := [.literal]
  basis :=
    { kind := .doctrinalOpinion
      sourceTitle := "中华人民共和国动物防疫法（2021年修订）第97条第1款、第100条第1款"
      effectiveDate := some 20210501
      scopeNote := "按“其中依法应当检疫而未检疫的，依照本法第一百条的规定处罚”全称字面转致，不限缩行为类型。" }
  status := .admissibleOpen
  applies := fun c => art29CoveredAct c.obj c.act = true
  holds := fun c => evalArt97Route .literalReferral c.obj c.act c.ground .established .undetermined .negated .negated = .art97Heavy

/-- 候选解释二（限缩转致回落前段）：仅当行为亦落入第100条第1款时转致，未检疫动物产品的生产、加工、贮藏回落第97条第1款前段重罚。 -/
@[legal_model] def narrowReferralFallbackCandidate : Candidate ReferralCase where
  id := "cn_05_027_art97p1_narrow_referral_fallback"
  provisionId := "cn_05_027#art97p1"
  methods := [.systematic, .purposive]
  basis :=
    { kind := .doctrinalOpinion
      sourceTitle := "中华人民共和国动物防疫法（2021年修订）第97条第1款、第100条第1款"
      effectiveDate := some 20210501
      scopeNote := "限缩“其中”至第100条第1款所承接之动物屠宰/经营/运输与动物产品经营/运输，避免转致落空。" }
  status := .admissibleOpen
  applies := fun c => art29CoveredAct c.obj c.act = true
  holds := fun c => evalArt97Route .narrowReferralFallback c.obj c.act c.ground .established .undetermined .negated .negated = .art97Heavy

@[legal_model] def art97ReferralCandidatesModel :
    LegalModel (Candidate ReferralCase × Candidate ReferralCase) :=
  ⟨{ source := sourceArt97p1
     methods := [.literal, .systematic, .purposive]
     conclusion := "并列保留第97条第1款转致条款的两种现行可接受候选解释（均标为 admissibleOpen），交由法学复核判断。"
     scopeNote := "两候选解释仅刻画是否落入第97条第1款前段重罚；不推定其中任一解释已获有权机关确认。"
     supporting := [⟨sourceArt100p1, .relatedProvision, "第100条第1款行为清单与第97条第1款存在差集。"⟩] },
   (literalReferralCandidate, narrowReferralFallbackCandidate)⟩

/-- “检疫不合格”（第29条第1款第3项后段）在第29条违反成立时，两种解释均不转致第100条，一律适用第97条第1款重罚。 -/
theorem art97_failed_quarantine_stays_heavy (mode : ReferralMode)
    (obj : SubjectObject) (act : CirculationAct)
    (hcov : art29CoveredAct obj act = true) :
    art97RouteModel.expected mode obj act .failedQuarantine .established .undetermined .negated .negated = .art97Heavy := by
  cases obj <;> cases act <;> first | rfl | exact absurd hcov (by decide)

/-- 对第100条第1款明列的动物屠宰/经营/运输及动物产品经营/运输，未检疫情形在两种解释下均一致转致第100条。 -/
theorem art97_modes_agree_on_art100_acts (mode : ReferralMode)
    (obj : SubjectObject) (act : CirculationAct)
    (h100 : art100p1CoveredAct obj act = true) :
    art97RouteModel.expected mode obj act .unquarantined .established .undetermined .negated .negated = .referredToArt100 := by
  cases obj <;> cases act <;> cases mode <;> first | rfl | exact absurd h100 (by decide)

/-- 反隐藏冲突核心定理：对未检疫动物产品实施生产、加工、贮藏时，全称转致落入处罚落空，限缩转致回落第97条前段重罚。 -/
theorem art97_referral_divergence_on_product_acts (act : CirculationAct)
    (h : act = .produce ∨ act = .process ∨ act = .store) :
    art97RouteModel.expected .literalReferral .animalProduct act .unquarantined .established .undetermined .negated .negated = .referralGap ∧
    art97RouteModel.expected .narrowReferralFallback .animalProduct act .unquarantined .established .undetermined .negated .negated = .art97Heavy := by
  rcases h with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

/-- 在 `CnLaw.Kernel.Interpretation` 框架下证成两候选解释在共同适用域上构成实质 `DisagreeOn`。 -/
theorem art97_referral_candidates_disagree :
    DisagreeOn (fun c : ReferralCase => art29CoveredAct c.obj c.act = true)
      literalReferralCandidate.holds narrowReferralFallbackCandidate.holds := by
  refine ⟨⟨.animalProduct, .store, .unquarantined⟩, rfl, Or.inr ⟨rfl, ?_⟩⟩
  intro h
  cases h

/-- 同一贮藏事实下，例外成立即豁免，未定则待定。排除例外后，仅未检疫事由受转致口径影响。 -/
theorem art97_product_storage_route (mode : ReferralMode) (g : ProhibitedGround)
    (temp disp meas : FactStatus) :
    art97RouteModel.expected mode .animalProduct .store g .established temp disp meas =
      match FactStatus.all [temp, disp, meas] with
      | .established => .exemptedByArt29p2
      | .undetermined => .pending
      | .negated =>
        match g, mode with
        | .unquarantined, .literalReferral => .referralGap
        | _, _ => .art97Heavy := by
  change evalArt97Route mode .animalProduct .store g .established temp disp meas = _
  unfold evalArt97Route art29p2Exempted
  simp only [art29CoveredAct, art29ExceptionAct, Bool.true_eq_false, ite_false]
  cases FactStatus.all [temp, disp, meas] <;> cases g <;> cases mode <;> rfl

/-! ## 六、第97条第1款罚款分档与 1 万元临界阶梯（整数分精确计算） -/

/-- 第97条第1款前段罚款区间（单位：整数分）：
货值金额不足 1 万元（`< 1_000_000` 分）时为 5 万元至 15 万元（`[5_000_000, 15_000_000]` 分）；
货值金额满 1 万元（`≥ 1_000_000` 分）时为货值金额 15 倍至 30 倍（`[15 * v, 30 * v]` 分）。 -/
@[legal_model] def art97FineBand (goodsValueFen : Nat) : FineBand :=
  if goodsValueFen < 1000000 then
    ⟨5000000, 15000000⟩
  else
    ⟨15 * goodsValueFen, 30 * goodsValueFen⟩

/-- 闭区间罚款合法性校验（两端均含“以上”“以下”本数）。 -/
@[legal_model] def withinFineBand (band : FineBand) (fineFen : Nat) : Bool :=
  decide (band.minFen ≤ fineFen ∧ fineFen ≤ band.maxFen)

/-- 检验拟处罚款（分）是否落入第97条第1款前段法定幅度。 -/
@[legal_model] def art97FineWithin (goodsValueFen fineFen : Nat) : Bool :=
  withinFineBand (art97FineBand goodsValueFen) fineFen

@[legal_model] def art97FineModel : LegalModel (Nat → Nat → Bool) :=
  ⟨{ source := sourceArt97p1
     methods := [.literal]
     conclusion := "货值不足一万元（严格小于 1,000,000 分）处五万元以上十五万元以下罚款；满一万元处货值十五倍以上三十倍以下罚款；“以上”“以下”均含本数。"
     scopeNote := "仅核算第97条第1款前段罚款金额区间，不涵盖责令改正、补救措施及没收，也不认定同类检疫合格货值金额之评估方法。"
     assumptions := ["货值金额与拟处罚款均以精确整数分计，不足一万元按 `< 1_000_000` 分理解。"]
     externalFacts := ["同类检疫合格动物、动物产品货值金额（分）已依法核定。"] },
   art97FineWithin⟩

/-- 第97条第1款罚款幅度全称充要刻画。 -/
theorem art97_fine_within_iff (goodsValueFen fineFen : Nat) :
    art97FineModel.expected goodsValueFen fineFen = true ↔
      (goodsValueFen < 1000000 ∧ 5000000 ≤ fineFen ∧ fineFen ≤ 15000000) ∨
      (1000000 ≤ goodsValueFen ∧ 15 * goodsValueFen ≤ fineFen ∧ fineFen ≤ 30 * goodsValueFen) := by
  change art97FineWithin goodsValueFen fineFen = true ↔ _
  unfold art97FineWithin withinFineBand art97FineBand
  by_cases h : goodsValueFen < 1000000
  · simp [h]; omega
  · simp [h]; omega

/-- 1 万元临界值精确阶梯性质：货值由 999,999 分增至 1,000,000 分（+1 分），下限跃升 1,000 万分（10 万元）、上限跃升 1,500 万分（15 万元），两档仅在 15 万元单点相接。 -/
theorem art97_threshold_one_fen_jump :
    art97FineBand 999999 = ⟨5000000, 15000000⟩ ∧
    art97FineBand 1000000 = ⟨15000000, 30000000⟩ ∧
    (art97FineBand 1000000).minFen - (art97FineBand 999999).minFen = 10000000 ∧
    (art97FineBand 1000000).maxFen - (art97FineBand 999999).maxFen = 15000000 ∧
    ∀ f, (art97FineModel.expected 999999 f = true ∧ art97FineModel.expected 1000000 f = true) ↔
      f = 15000000 := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro f
  rw [art97_fine_within_iff, art97_fine_within_iff]
  omega

/-- 第97条第1款上下限均随货值单调不减（存在阶梯跃升，但不存在罚则倒挂）。 -/
theorem art97_fine_monotone_bounds (v1 v2 : Nat) (h : v1 ≤ v2) :
    (art97FineBand v1).minFen ≤ (art97FineBand v2).minFen ∧
    (art97FineBand v1).maxFen ≤ (art97FineBand v2).maxFen := by
  unfold art97FineBand
  by_cases h1 : v1 < 1000000 <;> by_cases h2 : v2 < 1000000 <;> simp [h1, h2] <;> omega

/-! ## 七、第97条第2款：五年与终身从业禁止 -/

/-- 第97条第2款从业禁止适用的四类主体。 -/
@[legal_model, legal_non_action] inductive BanTarget where
  | violator
  | legalRepresentativeOrHead
  | directlyResponsibleSupervisor
  | otherDirectlyResponsiblePerson
  deriving DecidableEq, Repr

/-- 第97条第2款从业禁止期限分类。 -/
@[legal_model, legal_non_action] inductive BanDuration where
  | fiveYears
  | lifetime
  | none
  | pending
  deriving DecidableEq, Repr

attribute [legal_auxiliary "技术状态：因不构成第97条第1款重罚违反而未触发本款从业禁止"] BanDuration.none
attribute [legal_auxiliary "技术状态：前款归责路径或是否构成犯罪尚未核定，或转致第100条后是否仍适用本款待法学复核"] BanDuration.pending

/-- 第97条第2款从业禁止期限判定：仅在前款重罚成立时按是否构成犯罪区分五年或终身；
转致第100条或转致落空情形，因原文“前款规定的违法行为人”是否涵摄转致案件存在解释空间，保持 `pending` 而非静默排斥或扩张。 -/
@[legal_model] def evalArt97Ban (_target : BanTarget) (route : Art97Outcome)
    (constitutesCrime : FactStatus) : BanDuration :=
  match route with
  | .art97Heavy =>
    match constitutesCrime with
    | .established => .lifetime
    | .negated => .fiveYears
    | .undetermined => .pending
  | .exemptedByArt29p2 | .notTriggered => .none
  | .referredToArt100 | .referralGap | .pending => .pending

@[legal_model] def art97BanModel :
    LegalModel (BanTarget → Art97Outcome → FactStatus → BanDuration) :=
  ⟨{ source := sourceArt97p2
     methods := [.literal, .systematic]
     conclusion := "第97条第1款重罚违法行为人及其三类责任人员，未构成犯罪的自处罚决定作出之日起五年内不得从事相关活动，构成犯罪的终身不得从事相关活动；转致第100条情形保持待定。"
     scopeNote := "不计算具体公历五年届满日，也不代替刑事定罪裁判；“前款规定”是否覆盖转致第100条情形留待法学复核。"
     supporting := [⟨sourceArt97p1, .relatedProvision, "第97条第1款规定违法行为范围及转致。"⟩]
     externalFacts :=
       [ "自然人或单位是否属于违法行为人或其法定代表人（负责人）、直接负责的主管人员、其他直接责任人员。"
       , "是否经生效裁判认定构成犯罪。" ] },
   evalArt97Ban⟩

@[legal_model] def art97BanTargets : LegalModel (List BanTarget) :=
  ⟨{ source := sourceArt97p2
     methods := [.literal]
     conclusion := "第97条第2款明确四类从业禁止适用主体。"
     scopeNote := "仅限本款所列四类主体。" },
   [.violator, .legalRepresentativeOrHead, .directlyResponsibleSupervisor, .otherDirectlyResponsiblePerson]⟩

@[legal_model] def art97BanTargetsMapping : LegalModel.EnumerationMapping art97BanTargets :=
  { entries :=
      [ ("违法行为人", [.violator])
      , ("法定代表人（负责人）", [.legalRepresentativeOrHead])
      , ("直接负责的主管人员", [.directlyResponsibleSupervisor])
      , ("其他直接责任人员", [.otherDirectlyResponsiblePerson]) ]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def art97BanDurations : LegalModel (List BanDuration) :=
  ⟨{ source := sourceArt97p2
     methods := [.literal]
     conclusion := "第97条第2款设五年与终身两档从业禁止。"
     scopeNote := "none 与 pending 为技术评估状态。" },
   [.fiveYears, .lifetime]⟩

@[legal_model] def art97BanDurationsMapping : LegalModel.EnumerationMapping art97BanDurations :=
  { entries :=
      [ ("五年内不得从事相关活动", [.fiveYears])
      , ("终身不得从事", [.lifetime]) ]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 全称刻画第97条第2款五年禁止与终身禁止的触发条件。 -/
theorem art97_ban_duration_iff (t : BanTarget) (r : Art97Outcome) (crime : FactStatus) :
    (art97BanModel.expected t r crime = .fiveYears ↔ r = .art97Heavy ∧ crime = .negated) ∧
    (art97BanModel.expected t r crime = .lifetime ↔ r = .art97Heavy ∧ crime = .established) ∧
    (art97BanModel.expected t r crime = .none ↔ r = .exemptedByArt29p2 ∨ r = .notTriggered) := by
  change (evalArt97Ban t r crime = .fiveYears ↔ _) ∧
         (evalArt97Ban t r crime = .lifetime ↔ _) ∧
         (evalArt97Ban t r crime = .none ↔ _)
  cases r <;> cases crime <;> simp [evalArt97Ban]

/-! ## 八、第100条第1、2款：未附检疫证明/标志之分主体与非食用性利用罚则 -/

/-- 第100条第1款区分的两类受罚主体。 -/
@[legal_model, legal_non_action] inductive Art100Subject where
  | generalViolator
  | nonOwnerCarrier
  deriving DecidableEq, Repr

@[legal_model] def art100Subjects : LegalModel (List Art100Subject) :=
  ⟨{ source := sourceArt100p1
     methods := [.literal]
     conclusion := "第100条第1款区分一般违法行为人（按同类检疫合格货值一倍以下罚款）与货主以外的承运人（按运输费用倍数罚款）。"
     scopeNote := "仅限第100条第1款所列商业流通环节。" },
   [.generalViolator, .nonOwnerCarrier]⟩

@[legal_model] def art100SubjectsMapping : LegalModel.EnumerationMapping art100Subjects :=
  { entries :=
      [ ("处同类检疫合格动物、动物产品货值金额一倍以下罚款", [.generalViolator])
      , ("对货主以外的承运人", [.nonOwnerCarrier]) ]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第100条第1款一般违法行为人（货主等）罚款校验：“处……货值金额一倍以下罚款”（法定必处正额罚款，上限为 1 倍货值金额）。 -/
@[legal_model] def art100OwnerFineWithin (goodsValueFen fineFen : Nat) : Bool :=
  decide (0 < fineFen ∧ fineFen ≤ goodsValueFen)

@[legal_model] def art100OwnerFineModel : LegalModel (Nat → Nat → Bool) :=
  ⟨{ source := sourceArt100p1
     methods := [.literal]
     conclusion := "对一般违法行为人处同类检疫合格动物、动物产品货值金额一倍以下罚款；“处”表明须科处正额罚款，上限含一倍本数。"
     scopeNote := "未规定高于零的最低罚款数额；若核定货值为 0 分，则整数分域内不存在正额罚款，此为计量边界而非推定免罚。"
     assumptions := ["金额以整数分计；将必处表述“处……以下罚款”刻画为 `0 < fineFen ≤ goodsValueFen`。"]
     externalFacts := ["主体不属于货主以外的承运人，且同类检疫合格货值金额（分）已核定。"] },
   art100OwnerFineWithin⟩

/-- 第100条第1款货主以外承运人罚款区间（单位：整数分）：一般 3 倍至 5 倍运输费用，情节严重 5 倍至 10 倍运输费用。 -/
@[legal_model] def art100CarrierFineBand (serious : Bool) (freightFen : Nat) : FineBand :=
  if serious then
    ⟨5 * freightFen, 10 * freightFen⟩
  else
    ⟨3 * freightFen, 5 * freightFen⟩

/-- 检验拟处罚款（分）是否落入第100条第1款承运人法定幅度。 -/
@[legal_model] def art100CarrierFineWithin (serious : Bool) (freightFen fineFen : Nat) : Bool :=
  withinFineBand (art100CarrierFineBand serious freightFen) fineFen

@[legal_model] def art100CarrierFineModel : LegalModel (Bool → Nat → Nat → Bool) :=
  ⟨{ source := sourceArt100p1
     methods := [.literal]
     conclusion := "货主以外的承运人一般处运输费用三倍以上五倍以下罚款，情节严重的处五倍以上十倍以下罚款，两端均含本数。"
     scopeNote := "未明确“情节严重”的量化标准，由外部事实核定；无偿或未约定运费（运费 0 分）时区间退化为单点 0 分。"
     externalFacts := ["承运人确属货主以外主体、实际运输费用（分）及是否构成情节严重均已核定。"] },
   art100CarrierFineWithin⟩

/-- 第100条第2款非食用性利用动物未附检疫证明固定罚款区间：3,000 元至 10,000 元（300,000 至 1,000,000 分）。 -/
@[legal_model] def art100NonEdibleFineBand : FineBand :=
  ⟨300000, 1000000⟩

/-- 检验拟处罚款（分）是否落入第100条第2款法定幅度（前提：属于非食用性利用且未附检疫证明）。 -/
@[legal_model] def art100NonEdibleFineWithin (_use : NonEdibleUse)
    (missingCertificate : FactStatus) (fineFen : Nat) : Option Bool :=
  match missingCertificate with
  | .established => some (withinFineBand art100NonEdibleFineBand fineFen)
  | .negated | .undetermined => none

@[legal_model] def art100NonEdibleFineModel :
    LegalModel (NonEdibleUse → FactStatus → Nat → Option Bool) :=
  ⟨{ source := sourceArt100p2
     methods := [.literal]
     conclusion := "用于科研、展示、演出和比赛等非食用性利用的动物未附有检疫证明的，责令改正，处三千元以上一万元以下罚款（300,000 至 1,000,000 分）。"
     scopeNote := "仅在未附检疫证明事由已确立时返回罚款校验结果；未核定或已附有效证明时返回 none。"
     supporting := [⟨sourceArt51, .relatedProvision, "第51条规定该类非食用性利用动物应当附有检疫证明。"⟩]
     externalFacts := ["动物用途属于非食用性利用，且未附有有效检疫证明。"] },
   art100NonEdibleFineWithin⟩

/-- 第100条第1款一般违法行为人罚款幅度全称充要条件，及零货值无正额罚款边界。 -/
theorem art100_owner_fine_iff (goodsValueFen fineFen : Nat) :
    art100OwnerFineModel.expected goodsValueFen fineFen = true ↔
      0 < fineFen ∧ fineFen ≤ goodsValueFen := by
  exact decide_eq_true_iff

theorem art100_owner_zero_value_no_positive_fine (fineFen : Nat) :
    art100OwnerFineModel.expected 0 fineFen = false := by
  change decide (0 < fineFen ∧ fineFen ≤ 0) = false
  simp; omega

/-- 第100条第1款货主以外承运人罚款幅度全称充要条件。 -/
theorem art100_carrier_within_iff (serious : Bool) (freightFen fineFen : Nat) :
    art100CarrierFineModel.expected serious freightFen fineFen = true ↔
      (serious = false ∧ 3 * freightFen ≤ fineFen ∧ fineFen ≤ 5 * freightFen) ∨
      (serious = true ∧ 5 * freightFen ≤ fineFen ∧ fineFen ≤ 10 * freightFen) := by
  change art100CarrierFineWithin serious freightFen fineFen = true ↔ _
  unfold art100CarrierFineWithin withinFineBand art100CarrierFineBand
  cases serious <;> simp

/-- 第100条第1款承运人一般档与情节严重档仅在 5 倍运费单点相交，且运费为 0 分时两档均无法容纳正额罚款。 -/
theorem art100_carrier_tier_junction_iff (freightFen fineFen : Nat) :
    ((art100CarrierFineModel.expected false freightFen fineFen = true ∧
      art100CarrierFineModel.expected true freightFen fineFen = true) ↔
        fineFen = 5 * freightFen) ∧
    (0 < fineFen → art100CarrierFineModel.expected false 0 fineFen = false ∧
      art100CarrierFineModel.expected true 0 fineFen = false) := by
  constructor
  · rw [art100_carrier_within_iff, art100_carrier_within_iff]
    simp; omega
  · intro hpos
    unfold art100CarrierFineModel art100CarrierFineWithin withinFineBand art100CarrierFineBand
    simp; omega

/-- 第100条第2款非食用性利用动物未附检疫证明罚款充要条件及未确立时返回 `none`。 -/
theorem art100_non_edible_fine_iff (u : NonEdibleUse) (missing : FactStatus) (fineFen : Nat) :
    (art100NonEdibleFineModel.expected u missing fineFen = some true ↔
      missing = .established ∧ 300000 ≤ fineFen ∧ fineFen ≤ 1000000) ∧
    (art100NonEdibleFineModel.expected u missing fineFen = none ↔ missing ≠ .established) := by
  change (art100NonEdibleFineWithin u missing fineFen = some true ↔ _) ∧
         (art100NonEdibleFineWithin u missing fineFen = none ↔ _)
  unfold art100NonEdibleFineWithin withinFineBand art100NonEdibleFineBand
  cases missing <;> simp

/-! ## 九、共享动作概念的本专题解释适配
只提供跨专题抽象动作词义成分，不改变具体客体、条件、例外与罚则归属。 -/

@[legal_model] def circulationActConcepts :
    LegalModel (CirculationAct → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  ⟨{ source := sourceArt29p1
     methods := [.literal]
     conclusion := "将本法流通环节行为映射到跨专题抽象动作概念：屠宰/经营/生产/加工为实施业务行为（conduct），运输为运送（convey），贮藏（含暂存）为保管处置（manage）。"
     scopeNote := "仅作抽象动作分类适配，各环节对动物与动物产品的适用范围及法律后果仍由第29、51、97、100条具体模型约束。"
     supporting :=
       [ ⟨sourceArt29p2, .relatedProvision, "第29条第2款明列暂存与运输。"⟩
       , ⟨sourceArt51, .relatedProvision, "第51条明列屠宰、经营、运输。"⟩
       , ⟨sourceArt100p1, .relatedProvision, "第100条第1款明列屠宰、经营、运输。"⟩ ] },
   fun
     | .slaughter => [.conduct]
     | .trade => [.conduct]
     | .transport => [.convey]
     | .produce => [.conduct]
     | .process => [.conduct]
     | .store => [.manage]⟩

@[legal_model] def art29ExceptionActivityConcepts :
    LegalModel (Art29ExceptionActivity → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  ⟨{ source := sourceArt29p2
     methods := [.literal]
     conclusion := "暂存对应保管处置，运输对应运送。"
     scopeNote := "仅映射第2款动作，不认定第1款贮藏事实。" },
   fun
     | .temporaryStore => [.manage]
     | .transport => [.convey]⟩

/-! ## 十、模型临界值与反例回归（匿名 example） -/

-- 第29条：运输病死动物在集中无害化处理且采取防疫措施时豁免，未采取防疫措施时违法，防疫措施未核定时保持待定；第2款暂存豁免须同时满足集中无害化处理与防疫措施两项要件。
example :
    art29ProhibitionModel.expected .animal .transport .deadOrUnknownCause .established .undetermined .established .established = .negated ∧
    art29ProhibitionModel.expected .animal .transport .deadOrUnknownCause .established .undetermined .established .negated = .established ∧
    art29ProhibitionModel.expected .animal .transport .deadOrUnknownCause .established .undetermined .established .undetermined = .undetermined ∧
    art29p2Exempted .store .established .established .established = .established ∧
    art29p2Exempted .store .established .established .negated = .negated ∧
    art29p2Exempted .store .established .established .undetermined = .undetermined := by
  decide

-- 固定动物产品贮藏、检疫不合格及集中处理需要。先改变防疫措施，再检查非暂存和暂存属性未定。
example :
    art29ProhibitionModel.expected .animalProduct .store .failedQuarantine .established .established .established .established = .negated ∧
    art97RouteModel.expected .literalReferral .animalProduct .store .failedQuarantine .established .established .established .established = .exemptedByArt29p2 := by
  decide

example :
    art29ProhibitionModel.expected .animalProduct .store .failedQuarantine .established .established .established .negated = .established ∧
    art97RouteModel.expected .literalReferral .animalProduct .store .failedQuarantine .established .established .established .negated = .art97Heavy := by
  decide

example :
    art29ProhibitionModel.expected .animalProduct .store .failedQuarantine .established .established .established .undetermined = .undetermined ∧
    art97RouteModel.expected .literalReferral .animalProduct .store .failedQuarantine .established .established .established .undetermined = .pending := by
  decide

example :
    art29ProhibitionModel.expected .animalProduct .store .failedQuarantine .established .negated .established .undetermined = .established ∧
    art97RouteModel.expected .literalReferral .animalProduct .store .failedQuarantine .established .negated .established .undetermined = .art97Heavy := by
  decide

example :
    art29ProhibitionModel.expected .animalProduct .store .failedQuarantine .established .undetermined .established .established = .undetermined ∧
    art97RouteModel.expected .literalReferral .animalProduct .store .failedQuarantine .established .undetermined .established .established = .pending := by
  decide

-- 第51条：动物产品经营要求检疫证明+检疫标志，动物屠宰仅要求检疫证明，动物产品贮藏不在第51条列举内。
example :
    art51CommercialDutyModel.expected .animalProduct .trade = [.certificate, .mark] ∧
    art51CommercialDutyModel.expected .animal .slaughter = [.certificate] ∧
    art51CommercialDutyModel.expected .animalProduct .store = [] := by
  decide

-- 第97条第1款：货值 999,999 分与 1,000,000 分临界点边界值（±1 分）。
example :
    art97FineModel.expected 999999 4999999 = false ∧
    art97FineModel.expected 999999 5000000 = true ∧
    art97FineModel.expected 999999 15000000 = true ∧
    art97FineModel.expected 999999 15000001 = false ∧
    art97FineModel.expected 1000000 14999999 = false ∧
    art97FineModel.expected 1000000 15000000 = true ∧
    art97FineModel.expected 1000000 30000000 = true ∧
    art97FineModel.expected 1000000 30000001 = false := by
  decide

-- 第97条第1款转致分歧与检疫不合格不转致：
example :
    art97RouteModel.expected .literalReferral .animalProduct .store .unquarantined .established .undetermined .negated .negated = .referralGap ∧
    art97RouteModel.expected .narrowReferralFallback .animalProduct .store .unquarantined .established .undetermined .negated .negated = .art97Heavy ∧
    art97RouteModel.expected .literalReferral .animalProduct .store .failedQuarantine .established .undetermined .negated .negated = .art97Heavy ∧
    art97RouteModel.expected .literalReferral .animalProduct .trade .unquarantined .established .undetermined .negated .negated = .referredToArt100 := by
  decide

-- 第100条第1、2款边界值（货主1分/0分、承运人运费10,000分一般/严重、非食用性利用3,000元/10,000元±1分）：
example :
    art100OwnerFineModel.expected 0 0 = false ∧
    art100OwnerFineModel.expected 1 0 = false ∧
    art100OwnerFineModel.expected 1 1 = true ∧
    art100OwnerFineModel.expected 1 2 = false ∧
    art100CarrierFineModel.expected false 10000 29999 = false ∧
    art100CarrierFineModel.expected false 10000 30000 = true ∧
    art100CarrierFineModel.expected false 10000 50000 = true ∧
    art100CarrierFineModel.expected false 10000 50001 = false ∧
    art100CarrierFineModel.expected true 10000 49999 = false ∧
    art100CarrierFineModel.expected true 10000 50000 = true ∧
    art100CarrierFineModel.expected true 10000 100000 = true ∧
    art100CarrierFineModel.expected true 10000 100001 = false ∧
    art100NonEdibleFineModel.expected .exhibition .established 299999 = some false ∧
    art100NonEdibleFineModel.expected .exhibition .established 300000 = some true ∧
    art100NonEdibleFineModel.expected .exhibition .established 1000000 = some true ∧
    art100NonEdibleFineModel.expected .exhibition .established 1000001 = some false ∧
    art100NonEdibleFineModel.expected .exhibition .undetermined 300000 = none := by
  decide

end CnLaw.Semantics.Economic.AnimalEpidemic.QuarantineLiability
