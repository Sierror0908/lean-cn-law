import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 形式化范围：《全国人民代表大会常务委员会关于县级以下人民代表大会代表直接选举的若干规定》（1983年3月5日通过并施行，`cn_02_008`）

本模块对全国现行有效法律目录中 `cn_02_008` 的全部十项实质规则进行可计算建模、法源—解释绑定、全称边界证明与跨法谓词分歧核验：
- 第一、二项：县级及乡级七类行政单位选举委员会的设立、任命机关层级、六项核心职权及县级对乡级的指导关系；
- 第三、四、五项：精神病患者不行使选举权确认、严重刑事犯罪被羁押人员经检法决定停止行使选举权、五类（八种细分情形）准予行使选举权利人员及其投票方式，并显性刻画第五项第二款对管制、取保候审、监视居住三类非羁押人员的执行机关与返区投票规范空白；
- 第六、七项：县/自治县政府驻市区所属单位职工（强制归属）与驻乡镇非县级以下政府领导企事业组织职工（选择归属）的参选归属；
- 第八项：选区大小“每一选区选一至三名代表”的精确闭区间 `[1, 3]`；
- 第九项：临时外出选民书面委托代为投票（与2020年《选举法》第42条“不得超过三人”对照）与迁居未转户口选民凭原选区资格证明在现居住地参选；
- 第十项：选民（三人以上附议）推荐代表候选人名额不得超过本选区应选代表名额、选举委员会不得调换增减候选人名单、预选按得票多少排序，并显性证出1983年本规定“三人以上附议”与现行2020年《选举法》第30条第2款“十人以上联名”在 4 至 9 人区间的文本门槛分歧（按一人发起、另三人以上附议理解）。

## 模型边界与共用口径
- 本模块仅据1983年3月5日通过的官方现行文本（`cn_02_008`）及对照引用的2020年修正《选举法》（`cn_02_002`）条款建模，不替代地方选举实施细则或个案事实认定；
- 事实前提（如是否确实不能行使选举权利、是否经选举委员会确认、是否经检法决定停止行使选举权、是否取得原选区资格证明等）统一采用 `CnLaw.Organization.FactStatus` 三值逻辑，合取时已知否定优先，否则必要事实未核定则保持未定（`.undetermined`）；
- 本规定中“反革命案”（第四项）、“劳动教养”（第五项）等历史法律术语按1983年官方现行原文忠实保留，双语映射区分历史术语与不同机关的职权，不擅自改写原法条文本。
-/

namespace CnLaw.Semantics.Constitutional.DirectElection

open CnLaw CnLaw.Organization

/-! ## 第一、二项：选举委员会设立、任命机关与职权 -/

/-- 第一项明列的七类实行直接选举的县级以下行政单位；类型本身不证明现实机关已设立。 -/
@[legal_model, legal_non_action] inductive AdministrativeUnit where
  | county
  | autonomousCounty
  | nonDistrictedCity
  | municipalDistrict
  | township
  | ethnicTownship
  | town
  deriving DecidableEq, Repr

/-- 第一项明列的选举委员会组成人员任命机关层级：县级由本级人大常委会任命，乡级由县级人大常委会任命。 -/
@[legal_model, legal_non_action] inductive AppointingStandingCommittee where
  | ownLevelStandingCommittee
  | countyLevelStandingCommittee
  deriving DecidableEq, Repr

/-- 第二项明列的选举委员会六项核心职权及县级对乡级选举委员会的指导职权。 -/
@[legal_model, legal_action] inductive CommitteePower where
  | presideElection
  | registerAndReviewVoters
  | divideConstituenciesAndAllocateSeats
  | determineFormalCandidates
  | setElectionDate
  | determineValidityAndPublishElected
  | guideTownshipCommittee
  deriving DecidableEq, Repr

@[legal_source] def sourceItem1p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_008", "1983-03-05", ArticleId.body, "一(1)"⟩
  quotation := "一、县、自治县、不设区的市、市辖区、乡、民族乡、镇设立选举委员会。县、自治县、不设区的市、市辖区的选举委员会的组成人员由本级人民代表大会常务委员会任命。乡、民族乡、镇的选举委员会的组成人员由县、自治县、不设区的市、市辖区的人民代表大会常务委员会任命。"

@[legal_source] def sourceItem2p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_008", "1983-03-05", ArticleId.body, "二(1)"⟩
  quotation := "二、选举委员会的职权是：\n（一）主持本级人民代表大会代表的选举；\n（二）进行选民登记，审查选民资格，公布选民名单；受理对于选民名单不同意见的申诉，并做出决定；\n（三）划分选举本级人民代表大会代表的选区，分配各选区应选代表的名额；\n（四）根据较多数选民的意见，确定和公布正式代表候选人的名单；\n（五）规定选举日期；\n（六）确定选举结果是否有效，公布当选代表名单。"

@[legal_source] def sourceItem2p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_008", "1983-03-05", ArticleId.body, "二(2)"⟩
  quotation := "县、自治县、不设区的市、市辖区的选举委员会指导乡、民族乡、镇的选举委员会的工作。"

/-- 县级四类行政单位。 -/
@[legal_model] def countyLevelUnits : List AdministrativeUnit :=
  [.county, .autonomousCounty, .nonDistrictedCity, .municipalDistrict]

/-- 乡级三类行政单位。 -/
@[legal_model] def townshipLevelUnits : List AdministrativeUnit :=
  [.township, .ethnicTownship, .town]

/-- 第一项明列的七类设立选举委员会的行政单位全集。 -/
@[legal_model] def allDirectElectionUnits : List AdministrativeUnit :=
  countyLevelUnits ++ townshipLevelUnits

/-- 按行政单位层级确定任命其选举委员会组成人员的人大常委会层级。 -/
@[legal_model] def appointingBody (u : AdministrativeUnit) : AppointingStandingCommittee :=
  match u with
  | .county | .autonomousCounty | .nonDistrictedCity | .municipalDistrict =>
      .ownLevelStandingCommittee
  | .township | .ethnicTownship | .town =>
      .countyLevelStandingCommittee

/-- 仅县、自治县、不设区的市、市辖区的选举委员会指导乡、民族乡、镇的选举委员会的工作。 -/
@[legal_model] def guidesLowerCommittee (u : AdministrativeUnit) : Bool :=
  countyLevelUnits.contains u

/-- 第二项第一款明列的六项核心职权。 -/
@[legal_model] def committeeCorePowers : List CommitteePower :=
  [.presideElection, .registerAndReviewVoters, .divideConstituenciesAndAllocateSeats,
   .determineFormalCandidates, .setElectionDate, .determineValidityAndPublishElected]

/-- 按行政单位层级返回该级选举委员会依第二项所享有的职权清单。 -/
@[legal_model] def powersOfCommittee (u : AdministrativeUnit) : List CommitteePower :=
  if guidesLowerCommittee u then committeeCorePowers ++ [.guideTownshipCommittee]
  else committeeCorePowers

def item1Reading : Interpretation.Reading LawSource.SourceText where
  source := sourceItem1p1
  methods := [.literal, .systematic]
  conclusion := "七类县级以下行政单位均设立选举委员会；县级四类由本级人大常委会任命，乡级三类由县级人大常委会任命。"
  scopeNote := "仅确定设立范围与任命机关层级，不替代现实组成人员名单或职权衔接判断。"
  externalFacts := ["具体行政区划的法定层级与所属县级行政区划。"]

@[legal_model] def unitAppointmentPairs : LegalModel (List (AdministrativeUnit × AppointingStandingCommittee)) :=
  ⟨item1Reading, allDirectElectionUnits.map fun u => (u, appointingBody u)⟩

@[legal_model] def unitAppointmentMapping : LegalModel.EnumerationMapping unitAppointmentPairs :=
  { entries := [
      ("县", [(.county, .ownLevelStandingCommittee)]),
      ("自治县", [(.autonomousCounty, .ownLevelStandingCommittee)]),
      ("不设区的市", [(.nonDistrictedCity, .ownLevelStandingCommittee)]),
      ("市辖区", [(.municipalDistrict, .ownLevelStandingCommittee)]),
      ("乡", [(.township, .countyLevelStandingCommittee)]),
      ("民族乡", [(.ethnicTownship, .countyLevelStandingCommittee)]),
      ("镇", [(.town, .countyLevelStandingCommittee)])
    ]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def item1ModelBinding :=
  LegalModel.mk item1Reading (countyLevelUnits, townshipLevelUnits, allDirectElectionUnits, appointingBody)

def item2CoreReading : Interpretation.Reading LawSource.SourceText where
  source := sourceItem2p1
  methods := [.literal]
  conclusion := "选举委员会享有主持选举、选民登记与申诉决定、划分选区与分配名额、确定公布正式候选人名单、规定选举日期、确定选举结果有效性并公布当选名单六项职权。"
  scopeNote := "仅刻画1983年本规定第二项第一款明列六项职权，不含后续《选举法》新增职权或个案合法性审查。"

@[legal_model] def committeeCorePowersBinding : LegalModel (List CommitteePower) :=
  ⟨item2CoreReading, committeeCorePowers⟩

@[legal_model] def committeeCorePowersMapping : LegalModel.EnumerationMapping committeeCorePowersBinding :=
  { entries := [
      ("主持本级人民代表大会代表的选举", [.presideElection]),
      ("选民登记", [.registerAndReviewVoters]),
      ("划分选举本级人民代表大会代表的选区", [.divideConstituenciesAndAllocateSeats]),
      ("确定和公布正式代表候选人的名单", [.determineFormalCandidates]),
      ("规定选举日期", [.setElectionDate]),
      ("确定选举结果是否有效", [.determineValidityAndPublishElected])
    ]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

def item2GuidanceReading : Interpretation.Reading LawSource.SourceText where
  source := sourceItem2p2
  methods := [.literal, .systematic]
  conclusion := "县、自治县、不设区的市、市辖区的选举委员会指导乡、民族乡、镇的选举委员会的工作。"
  scopeNote := "仅刻画1983年原文之“指导”职权；2020年《选举法》第9条第2款已规定乡级选举委员会受县级人大常委会领导，领导主体与县级选举委员会不同，不推定替代指导职权。"
  supporting := [⟨sourceItem2p1, .relatedProvision, "同条第一款明列选举委员会的六项通用职权。"⟩]

@[legal_model] def committeeGuidanceBinding : LegalModel (List CommitteePower) :=
  ⟨item2GuidanceReading, [.guideTownshipCommittee]⟩

@[legal_model] def committeeGuidanceMapping : LegalModel.EnumerationMapping committeeGuidanceBinding :=
  { entries := [("指导乡、民族乡、镇的选举委员会的工作", [.guideTownshipCommittee])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def item2ModelBinding :=
  LegalModel.mk item2GuidanceReading (guidesLowerCommittee, powersOfCommittee)

/-- 选举委员会职权到共享抽象动作概念的本规定解释适配器。 -/
@[legal_model] def committeePowerActionConcepts :
    LegalModel (CommitteePower → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  LegalModel.mk
    { source := sourceItem2p1
      methods := [.literal]
      conclusion := "将第二项明列的七项选举委员会职权拆解为共享抽象动作成分，不扩大原条文职权主体或对象。"
      scopeNote := "仅作本规定第二项职权的动作成分映射。"
      supporting := [⟨sourceItem2p2, .relatedProvision, "第二项第二款明列县级选举委员会对乡级选举委员会的指导职权。"⟩] }
    (fun
      | .presideElection => [.preside]
      | .registerAndReviewVoters => [.examine, .publish, .decide]
      | .divideConstituenciesAndAllocateSeats => [.divide, .assign]
      | .determineFormalCandidates => [.decide, .publish]
      | .setElectionDate => [.prescribe]
      | .determineValidityAndPublishElected => [.decide, .publish]
      | .guideTownshipCommittee => [.lead])

/-- 县级四类由本级人大常委会任命且具有指导乡级职权，乡级三类由县级人大常委会任命且无指导职权。 -/
theorem appointing_and_guidance_iff (u : AdministrativeUnit) :
    (appointingBody u = .ownLevelStandingCommittee ↔ guidesLowerCommittee u = true) ∧
    (appointingBody u = .countyLevelStandingCommittee ↔ guidesLowerCommittee u = false) := by
  cases u <;> decide

/-- 县级选举委员会享有全部七项职权，乡级选举委员会享有六项核心职权且不含指导职权。 -/
theorem committee_power_count_by_level (u : AdministrativeUnit) :
    (guidesLowerCommittee u = true → (powersOfCommittee u).length = 7 ∧ .guideTownshipCommittee ∈ powersOfCommittee u) ∧
    (guidesLowerCommittee u = false → (powersOfCommittee u).length = 6 ∧ .guideTownshipCommittee ∉ powersOfCommittee u) := by
  cases u <;> decide

/-! ## 第三、四、五项：特殊情形人员的选举权利与投票方式 -/

/-- 第三、四、五项明列的十种特殊情形人员类别（保留1983年官方原文表述）。 -/
@[legal_model, legal_non_action] inductive SpecialVoterCategory where
  | mentalIllnessIncapable
  | detainedSeriousCrimeWithSuspension
  | fixedTermImprisonmentNoDeprivation
  | criminalDetentionNoDeprivation
  | publicSurveillanceNoDeprivation
  | detainedWithoutSuspensionDecision
  | bailPendingTrial
  | residentialSurveillance
  | reeducationThroughLabor
  | administrativeDetention
  deriving DecidableEq, Repr

/-- 特殊情形人员在选举权利行使上的法定状态；`undetermined` 为事实未核定时的技术保留态。 -/
@[legal_model, legal_non_action] inductive VotingRightStatus where
  | notExercised
  | suspendedDuringDetention
  | outsideScope
  | permitted
  | undetermined
  deriving DecidableEq, Repr

attribute [legal_auxiliary "第四项与第五项（二）均不适用，不判断其他条项下的权利"] VotingRightStatus.outsideScope
attribute [legal_auxiliary "确认、决定或前置事实未核定时保留未定状态，非原文明列结果"] VotingRightStatus.undetermined

/-- 第五项第二款明列的三种特别投票方式。 -/
@[legal_model, legal_non_action] inductive SpecialVotingMethod where
  | mobileBallotBox
  | proxyVote
  | returnToOriginalConstituency
  deriving DecidableEq, Repr

@[legal_source] def sourceItem3 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_008", "1983-03-05", ArticleId.body, "三"⟩
  quotation := "三、精神病患者不能行使选举权利的，经选举委员会确认，不行使选举权利。"

@[legal_source] def sourceItem4 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_008", "1983-03-05", ArticleId.body, "四"⟩
  quotation := "四、因反革命案或者其他严重刑事犯罪案被羁押，正在受侦查、起诉、审判的人，经人民检察院或者人民法院决定，在被羁押期间停止行使选举权利。"

@[legal_source] def sourceItem5p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_008", "1983-03-05", ArticleId.body, "五(1)"⟩
  quotation := "五、下列人员准予行使选举权利：\n（一）被判处有期徒刑、拘役、管制而没有附加剥夺政治权利的；\n（二）被羁押，正在受侦查、起诉、审判，人民检察院或者人民法院没有决定停止行使选举权利的；\n（三）正在取保候审或者被监视居住的；\n（四）正在被劳动教养的；\n（五）正在受拘留处罚的。"

@[legal_source] def sourceItem5p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_008", "1983-03-05", ArticleId.body, "五(2)"⟩
  quotation := "以上所列人员参加选举，由选举委员会和执行监禁、羁押、拘留或者劳动教养的机关共同决定，可以在流动票箱投票，或者委托有选举权的亲属或者其他选民代为投票。被判处拘役、受拘留处罚或者被劳动教养的人也可以在选举日回原选区参加选举。"

/-- 第三项：精神病患者不能行使选举权利且经选举委员会确认时不行使选举权利；任一要件否定则不依本项排除，否则有未核定要件则保持未定。 -/
@[legal_model] def mentalIllnessRightStatus (cannotExercise committeeConfirmed : FactStatus) : VotingRightStatus :=
  match FactStatus.and cannotExercise committeeConfirmed with
  | .established => .notExercised
  | .negated => .permitted
  | .undetermined => .undetermined

/-- 第四项与第五项（二）共用羁押和诉讼阶段。serious 表示羁押所涉案件属第四项。
已否定的必要条件优先排除对应规则。第五项（二）无需核定案情严重性。 -/
@[legal_model] def detainedSuspensionStatus
    (detained serious process decided : FactStatus) : VotingRightStatus :=
  match FactStatus.and detained process, decided, serious with
  | .negated, _, _ => .outsideScope
  | _, .established, .negated => .outsideScope
  | .established, .negated, _ => .permitted
  | .established, .established, .established => .suspendedDuringDetention
  | _, _, _ => .undetermined

/-- 第五项第一款明列的八种准予行使选举权利的细分人员类别。 -/
@[legal_model] def permittedSpecialCategories : List SpecialVoterCategory :=
  [.fixedTermImprisonmentNoDeprivation, .criminalDetentionNoDeprivation,
   .publicSurveillanceNoDeprivation, .detainedWithoutSuspensionDecision,
   .bailPendingTrial, .residentialSurveillance, .reeducationThroughLabor,
   .administrativeDetention]

/-- 按已核定全部要件的类别返回状态，羁押类别均须处于侦查、起诉或审判阶段。 -/
@[legal_model] def categoryRightStatus : SpecialVoterCategory → VotingRightStatus
  | .mentalIllnessIncapable => .notExercised
  | .detainedSeriousCrimeWithSuspension => .suspendedDuringDetention
  | _ => .permitted

/-- 第五项第二款允许在选举日回原选区参加选举的三类人员。 -/
@[legal_model] def returnableCategories : List SpecialVoterCategory :=
  [.criminalDetentionNoDeprivation, .administrativeDetention, .reeducationThroughLabor]

/-- 第五项第二款明列“执行监禁、羁押、拘留或者劳动教养的机关”可直接对应的五类羁押/监禁人员；管制、取保候审、监视居住在文本中无字面对应的该四类执行机关。 -/
@[legal_model] def hasExplicitCustodialCoDecisionAgency : SpecialVoterCategory → Bool
  | .fixedTermImprisonmentNoDeprivation
  | .criminalDetentionNoDeprivation
  | .detainedWithoutSuspensionDecision
  | .reeducationThroughLabor
  | .administrativeDetention => true
  | _ => false

/-- 按第五项第二款确定各准予行使选举权利类别的法定明列投票方式；第三、四项不享有投票方式。 -/
@[legal_model] def specialVotingMethods (cat : SpecialVoterCategory) : List SpecialVotingMethod :=
  match categoryRightStatus cat with
  | .permitted =>
      if returnableCategories.contains cat then
        [.mobileBallotBox, .proxyVote, .returnToOriginalConstituency]
      else
        [.mobileBallotBox, .proxyVote]
  | _ => []

def item3Reading : Interpretation.Reading LawSource.SourceText where
  source := sourceItem3
  methods := [.literal]
  conclusion := "精神病患者须同时满足不能行使选举权利且经选举委员会确认两要件，方不行使选举权利。"
  scopeNote := "无已知否定且有要件未核定时保持未定，不推定丧失选民资格；对应2020年《选举法》第27条第2款“不列入选民名单”。"
  externalFacts := ["医疗/事实上的不能行使选举权利状态及选举委员会确认决定。"]

@[legal_model] def item3OutcomeList : LegalModel (List (SpecialVoterCategory × VotingRightStatus)) :=
  ⟨item3Reading, [(.mentalIllnessIncapable, .notExercised)]⟩

@[legal_model] def item3OutcomeMapping : LegalModel.EnumerationMapping item3OutcomeList :=
  { entries := [("精神病患者不能行使选举权利", [(.mentalIllnessIncapable, .notExercised)])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def item3ModelBinding :=
  LegalModel.mk item3Reading mentalIllnessRightStatus

def item4Reading : Interpretation.Reading LawSource.SourceText where
  source := sourceItem4
  methods := [.literal, .systematic]
  conclusion := "停止行使选举权利须同时满足被羁押、所涉案件为反革命案或其他严重刑事犯罪案、正在受侦查、起诉或审判及检法作出停止决定四要件；仅限被羁押期间。"
  scopeNote := "公安机关无权单独决定停止；1997年《刑法》已将“反革命罪”改为“危害国家安全罪”，本模型保留1983年原文用语。"
  supporting := [⟨sourceItem5p1, .relatedProvision, "第五项（二）独立规定：正在受侦查、起诉或审判且检法未决定停止的被羁押人准予行使选举权利。"⟩]
  externalFacts := ["案件性质、羁押与诉讼阶段、以及人民检察院或人民法院决定。"]

@[legal_model] def item4OutcomeList : LegalModel (List (SpecialVoterCategory × VotingRightStatus)) :=
  ⟨item4Reading, [(.detainedSeriousCrimeWithSuspension, .suspendedDuringDetention)]⟩

@[legal_model] def item4OutcomeMapping : LegalModel.EnumerationMapping item4OutcomeList :=
  { entries := [("停止行使选举权利", [(.detainedSeriousCrimeWithSuspension, .suspendedDuringDetention)])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def item4ModelBinding :=
  LegalModel.mk item4Reading detainedSuspensionStatus

def item5p1Reading : Interpretation.Reading LawSource.SourceText where
  source := sourceItem5p1
  methods := [.literal]
  conclusion := "五项八类人员准予行使选举权利；第（一）项以没有附加剥夺政治权利为前提，第（二）项以被羁押、正在受侦查、起诉或审判且检法未决定停止为前提。"
  scopeNote := "劳动教养制度已于2013-12-28经全国人大常委会决定废止，本模型忠实保留1983年原文类别以供历史与现行对照。"

@[legal_model] def item5PermittedPairs : LegalModel (List (SpecialVoterCategory × VotingRightStatus)) :=
  ⟨item5p1Reading, permittedSpecialCategories.map fun c => (c, .permitted)⟩

@[legal_model] def item5PermittedMapping : LegalModel.EnumerationMapping item5PermittedPairs :=
  { entries := [
      ("有期徒刑", [(.fixedTermImprisonmentNoDeprivation, .permitted)]),
      ("拘役", [(.criminalDetentionNoDeprivation, .permitted)]),
      ("管制", [(.publicSurveillanceNoDeprivation, .permitted)]),
      ("没有决定停止行使选举权利", [(.detainedWithoutSuspensionDecision, .permitted)]),
      ("取保候审", [(.bailPendingTrial, .permitted)]),
      ("被监视居住", [(.residentialSurveillance, .permitted)]),
      ("被劳动教养", [(.reeducationThroughLabor, .permitted)]),
      ("受拘留处罚", [(.administrativeDetention, .permitted)])
    ]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

def item5p2Reading : Interpretation.Reading LawSource.SourceText where
  source := sourceItem5p2
  methods := [.literal, .systematic]
  conclusion := "准予行使选举权利人员可在流动票箱投票或委托代为投票；仅拘役、拘留处罚、劳动教养三类明文允许在选举日回原选区参加选举。"
  scopeNote := "第一句“执行监禁、羁押、拘留或者劳动教养的机关”字面未涵盖管制、取保候审、监视居住三类非羁押人员，属待复核规范空白。"
  supporting := [⟨sourceItem5p1, .relatedProvision, "第五项第一款界定“以上所列人员”的全部八类范围。"⟩]

@[legal_model] def item5MethodsBinding : LegalModel (List SpecialVotingMethod) :=
  ⟨item5p2Reading, [.mobileBallotBox, .proxyVote, .returnToOriginalConstituency]⟩

@[legal_model] def item5MethodsMapping : LegalModel.EnumerationMapping item5MethodsBinding :=
  { entries := [
      ("流动票箱投票", [.mobileBallotBox]),
      ("委托有选举权的亲属或者其他选民代为投票", [.proxyVote]),
      ("在选举日回原选区参加选举", [.returnToOriginalConstituency])
    ]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def item5ModelBinding :=
  LegalModel.mk item5p2Reading
    (permittedSpecialCategories, categoryRightStatus, returnableCategories,
     hasExplicitCustodialCoDecisionAgency, specialVotingMethods)

/-- 第三项全称刻画：不行使选举权利当且仅当不能行使选举权利与选举委员会确认同时成立。 -/
theorem mental_illness_not_exercised_iff (cannotExercise committeeConfirmed : FactStatus) :
    mentalIllnessRightStatus cannotExercise committeeConfirmed = .notExercised ↔
      cannotExercise = .established ∧ committeeConfirmed = .established := by
  cases cannotExercise <;> cases committeeConfirmed <;> decide

/-- 第四项仅在羁押期间停止行使。 -/
theorem detained_suspension_iff (detained serious process decided : FactStatus) :
    detainedSuspensionStatus detained serious process decided = .suspendedDuringDetention ↔
      detained = .established ∧ serious = .established ∧ process = .established ∧
      decided = .established := by
  cases detained <;> cases serious <;> cases process <;> cases decided <;> decide

/-- 第五项（二）独立准予条件。 -/
theorem detained_permission_iff (detained serious process decided : FactStatus) :
    detainedSuspensionStatus detained serious process decided = .permitted ↔
      detained = .established ∧ process = .established ∧ decided = .negated := by
  cases detained <;> cases serious <;> cases process <;> cases decided <;> decide

theorem detained_outside_scope_iff (detained serious process decided : FactStatus) :
    detainedSuspensionStatus detained serious process decided = .outsideScope ↔
      detained = .negated ∨ process = .negated ∨ (decided = .established ∧ serious = .negated) := by
  cases detained <;> cases serious <;> cases process <;> cases decided <;> decide

/-- 第五项第二款返区投票边界：在全部十类特殊人员中，仅拘役、拘留处罚、劳动教养三类明文允许在选举日回原选区参加选举。 -/
theorem return_to_constituency_iff (cat : SpecialVoterCategory) :
    .returnToOriginalConstituency ∈ specialVotingMethods cat ↔
      cat = .criminalDetentionNoDeprivation ∨
      cat = .administrativeDetention ∨
      cat = .reeducationThroughLabor := by
  cases cat <;> decide

/-- 反隐藏规范空白见证（第五项）：管制、取保候审、监视居住三类人员依第五项第一款准予行使选举权利，但在第五项第二款中既无字面对应的“执行监禁、羁押、拘留或者劳动教养的机关”，也不在“回原选区参加选举”明列三类之内。 -/
theorem non_custodial_gap_witness (cat : SpecialVoterCategory) :
    (categoryRightStatus cat = .permitted ∧ hasExplicitCustodialCoDecisionAgency cat = false) ↔
      cat = .publicSurveillanceNoDeprivation ∨
      cat = .bailPendingTrial ∨
      cat = .residentialSurveillance := by
  cases cat <;> decide

/-! ## 第六、七项：驻外机关与企事业单位职工的参选归属 -/

/-- 第六、七项明列的职工参选归属规则类型：第六项为强制排他，第七项为许可选择。 -/
@[legal_model, legal_non_action] inductive EmployeeElectionParticipation where
  | countyOnlyMandatory
  | countyOnlyOptional
  | notApplicable
  | undetermined
  deriving DecidableEq, Repr

attribute [legal_auxiliary "前置驻地或隶属事实否定时的不适用状态，非原文明列后果"] EmployeeElectionParticipation.notApplicable
attribute [legal_auxiliary "前置驻地或隶属事实未核定时的未定状态，非原文明列后果"] EmployeeElectionParticipation.undetermined

@[legal_source] def sourceItem6 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_008", "1983-03-05", ArticleId.body, "六"⟩
  quotation := "六、县、自治县的人民政府驻地在市区内的，其所属机关、团体和企业事业组织的职工，参加县、自治县的人民代表大会代表的选举，不参加市、市辖区的人民代表大会代表的选举。"

@[legal_source] def sourceItem7 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_008", "1983-03-05", ArticleId.body, "七"⟩
  quotation := "七、驻在乡、民族乡、镇的不属于县级以下人民政府领导的企业事业组织的职工，可以只参加县级人民代表大会代表的选举，不参加乡、民族乡、镇的人民代表大会代表的选举。"

/-- 第六项：县/自治县政府驻市区内且为所属机关团体企事业组织职工的，强制仅参加县/自治县选举、不参加市/市辖区选举。 -/
@[legal_model] def countySeatInCityEmployeeRule
    (countyGovInUrbanDistrict belongsToCountyOrg : FactStatus) : EmployeeElectionParticipation :=
  match FactStatus.and countyGovInUrbanDistrict belongsToCountyOrg with
  | .established => .countyOnlyMandatory
  | .negated => .notApplicable
  | .undetermined => .undetermined

/-- 第七项：驻在乡/民族乡/镇且不属于县级以下人民政府领导的企事业组织职工，可以只参加县级选举而不参加乡级选举（许可性规则）。 -/
@[legal_model] def townshipResidentHigherOrgEmployeeRule
    (locatedInTownship notLedByBelowCountyGov : FactStatus) : EmployeeElectionParticipation :=
  match FactStatus.and locatedInTownship notLedByBelowCountyGov with
  | .established => .countyOnlyOptional
  | .negated => .notApplicable
  | .undetermined => .undetermined

def item6Reading : Interpretation.Reading LawSource.SourceText where
  source := sourceItem6
  methods := [.literal]
  conclusion := "县、自治县人民政府驻地在市区内时，其所属机关、团体和企事业组织职工强制参加县/自治县选举，不参加市/市辖区选举。"
  scopeNote := "仅判断归属规则是否触发，不代替具体单位隶属关系核查。"
  externalFacts := ["县/自治县政府驻地是否在市区内、职工所在单位是否属其所属组织。"]

@[legal_model] def item6OutcomeBinding : LegalModel (List EmployeeElectionParticipation) :=
  ⟨item6Reading, [.countyOnlyMandatory]⟩

@[legal_model] def item6OutcomeMapping : LegalModel.EnumerationMapping item6OutcomeBinding :=
  { entries := [("不参加市、市辖区的人民代表大会代表的选举", [.countyOnlyMandatory])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def item6ModelBinding :=
  LegalModel.mk item6Reading countySeatInCityEmployeeRule

def item7Reading : Interpretation.Reading LawSource.SourceText where
  source := sourceItem7
  methods := [.literal]
  conclusion := "驻在乡、民族乡、镇的不属于县级以下人民政府领导的企事业组织职工，可以只参加县级选举而不参加乡级选举。"
  scopeNote := "原文采用“可以只参加”，属许可性选择而非如第六项的强制排他；职工仍可依法参加乡级选举的实践细节须结合地方实施细则。"
  externalFacts := ["企业事业组织是否驻在乡/民族乡/镇、是否不属于县级以下人民政府领导。"]

@[legal_model] def item7OutcomeBinding : LegalModel (List EmployeeElectionParticipation) :=
  ⟨item7Reading, [.countyOnlyOptional]⟩

@[legal_model] def item7OutcomeMapping : LegalModel.EnumerationMapping item7OutcomeBinding :=
  { entries := [("可以只参加县级人民代表大会代表的选举", [.countyOnlyOptional])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def item7ModelBinding :=
  LegalModel.mk item7Reading townshipResidentHigherOrgEmployeeRule

/-- 第六项与第七项全称刻画：第六项触发强制排他，第七项触发许可选择，任一要件未核定均保持未定。 -/
theorem employee_participation_iff (a b : FactStatus) :
    (countySeatInCityEmployeeRule a b = .countyOnlyMandatory ↔ a = .established ∧ b = .established) ∧
    (townshipResidentHigherOrgEmployeeRule a b = .countyOnlyOptional ↔ a = .established ∧ b = .established) := by
  cases a <;> cases b <;> decide

/-! ## 第八、九、十项：选区名额、外出委托/迁居投票与候选人推荐边界（含跨法谓词分歧证明） -/

@[legal_source] def sourceItem8 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_008", "1983-03-05", ArticleId.body, "八"⟩
  quotation := "八、选区的大小，按照每一选区选一至三名代表划分。"

@[legal_source] def sourceItem9p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_008", "1983-03-05", ArticleId.body, "九(1)"⟩
  quotation := "九、选民在选举期间临时在外地劳动、工作或者居住，不能回原选区参加选举的，经原居住地的选举委员会认可，可以书面委托有选举权的亲属或者其他选民在原选区代为投票。"

@[legal_source] def sourceItem9p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_008", "1983-03-05", ArticleId.body, "九(2)"⟩
  quotation := "选民实际上已经迁居外地但是没有转出户口的，在取得原选区选民资格的证明后，可以在现居住地的选区参加选举。"

@[legal_source] def sourceItem10p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_008", "1983-03-05", ArticleId.body, "十(1)"⟩
  quotation := "十、每一选民（三人以上附议）推荐的代表候选人的名额，不得超过本选区应选代表的名额。"

@[legal_source] def sourceItem10p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_008", "1983-03-05", ArticleId.body, "十(2)"⟩
  quotation := "选民和各政党、各人民团体推荐的代表候选人都应当列入代表候选人名单，选举委员会不得调换或者增减。"

@[legal_source] def sourceItem10p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_008", "1983-03-05", ArticleId.body, "十(3)"⟩
  quotation := "正式代表候选人名单，经过预选确定的，按得票多少的顺序排列。"

/-- 对比法源：2020年修正《选举法》第30条第2款（选民十人以上联名推荐代表候选人）。 -/
@[legal_source] def sourceElectoralLaw2020Art30p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_002", "2020-10-17", 30, "2"⟩
  quotation := "各政党、各人民团体，可以联合或者单独推荐代表候选人。选民或者代表，十人以上联名，也可以推荐代表候选人。"

/-- 对比法源：2020年修正《选举法》第42条（每一选民接受的委托不得超过三人）。 -/
@[legal_source] def sourceElectoralLaw2020Art42 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_002", "2020-10-17", 42, "1"⟩
  quotation := "每一选民接受的委托不得超过三人，并应当按照委托人的意愿代为投票。"

/-- 第八项：每一选区应选代表名额须在 1 至 3 名（含端点）之间。 -/
@[legal_model] def validConstituencySeats (seats : Nat) : Bool :=
  1 ≤ seats && seats ≤ 3

def item8Reading : Interpretation.Reading LawSource.SourceText where
  source := sourceItem8
  methods := [.literal]
  conclusion := "每一选区应选代表名额须为 1、2 或 3 名，0 名及 4 名以上均不符合本项划分标准。"
  scopeNote := "与2020年《选举法》第25条第2款“按照每一选区选一名至三名代表划分”口径一致；不含人口比例计算。"

@[legal_model] def item8ModelBinding :=
  LegalModel.mk item8Reading validConstituencySeats

/-- 第八项闭区间边界定理：0 名与 4 名以上均无效，合法名额恰好为 1、2、3。 -/
theorem valid_constituency_seats_iff (seats : Nat) :
    validConstituencySeats seats = true ↔ seats = 1 ∨ seats = 2 ∨ seats = 3 := by
  unfold validConstituencySeats
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- 第九项第一款：临时外出选民书面委托代为投票的四项文本条件，未判断受托人数或最终许可。 -/
@[legal_model] def item9ProxyConditions
    (temporarilyAwayCannotReturn committeeApproved writtenAuthorization proxyHasVotingRight : FactStatus) : FactStatus :=
  FactStatus.all [temporarilyAwayCannotReturn, committeeApproved, writtenAuthorization, proxyHasVotingRight]

/-- 结合2020年《选举法》第42条规定的“每一选民接受的委托不得超过三人”上限（`existingProxies` 为受托人本次接受前已承接的委托份数，不含本次）。 -/
@[legal_model] def item9ConditionsWithArt42Cap
    (temporarilyAwayCannotReturn committeeApproved writtenAuthorization proxyHasVotingRight : FactStatus)
    (existingProxies : Nat) : FactStatus :=
  FactStatus.and
    (item9ProxyConditions temporarilyAwayCannotReturn committeeApproved writtenAuthorization proxyHasVotingRight)
    (FactStatus.ofBool (existingProxies + 1 ≤ 3))

/-- 第九项第二款：迁居外地未转户口选民在现居住地选区参选的条件（实际迁居未转户口且取得原选区选民资格证明）。 -/
@[legal_model] def relocatedVoteAllowed
    (actuallyRelocatedWithoutHukouTransfer hasOriginalEligibilityProof : FactStatus) : FactStatus :=
  FactStatus.and actuallyRelocatedWithoutHukouTransfer hasOriginalEligibilityProof

def item9Reading : Interpretation.Reading LawSource.SourceText where
  source := sourceItem9p1
  methods := [.literal, .systematic]
  conclusion := "临时外出委托须满足不能回原选区、原居住地选举委员会认可、书面委托、受托人有选举权四要件；迁居未转户口须取得原选区选民资格证明。"
  scopeNote := "1983年本规定第九项第一款未规定受托人数上限，不据此推定第四份委托合法。2015年版《选举法》第41条已有三人上限。"
  supporting := [
    ⟨sourceItem9p2, .relatedProvision, "第九项第二款规定迁居未转户口选民凭证明在现居住地参选。"⟩,
    ⟨sourceElectoralLaw2020Art42, .companionNorm, "2020年《选举法》第42条规定每一选民接受委托不得超过三人的上限。"⟩
  ]
  externalFacts := ["外出事由、书面授权形式、受托人选举权、已有受托份数及原选区资格证明。"]

@[legal_model] def item9ModelBinding :=
  LegalModel.mk item9Reading (item9ProxyConditions, item9ConditionsWithArt42Cap, relocatedVoteAllowed)

/-- 第九项第一款与2020年《选举法》第42条对照定理：当受托人已承接至少3份委托（即本次将为第4份及以上）且四项基础要件均成立时，第九项四条件成立而加入第42条上限后不成立。 -/
theorem proxy_cap_divergence (existingProxies : Nat) :
    (item9ProxyConditions .established .established .established .established = .established ∧
     item9ConditionsWithArt42Cap .established .established .established .established existingProxies = .negated) ↔
      3 ≤ existingProxies := by
  unfold item9ConditionsWithArt42Cap item9ProxyConditions
  by_cases h : existingProxies + 1 ≤ 3 <;>
    simp [FactStatus.all, FactStatus.and, FactStatus.ofBool, h] <;> omega

/-- 第九项第二款全称刻画：迁居未转户口选民在现居住地参选，当且仅当实际迁居未转户口与取得原选区资格证明均成立。 -/
theorem relocated_vote_iff (relocated proof : FactStatus) :
    relocatedVoteAllowed relocated proof = .established ↔
      relocated = .established ∧ proof = .established := by
  cases relocated <;> cases proof <;> decide

/-- 第十项第一款（1983年本规定口径）：每一选民（三人以上附议，即发起人1人+附议人≥3人，总联名人数≥4人）推荐的代表候选人名额须为正且不得超过本选区合法应选代表名额（1至3名）。 -/
@[legal_model] def voterNominationValid1983 (totalVoters seats nominated : Nat) : Bool :=
  4 ≤ totalVoters && validConstituencySeats seats && 1 ≤ nominated && nominated ≤ seats

/-- 2020年《选举法》第30条第2款及第3款对照口径：选民十人以上联名（总联名人数≥10人）方可推荐代表候选人，且推荐名额不得超过本选区应选代表名额。 -/
@[legal_model] def voterNominationValid2020 (totalVoters seats nominated : Nat) : Bool :=
  10 ≤ totalVoters && validConstituencySeats seats && 1 ≤ nominated && nominated ≤ seats

/-- 第十项第二款：用稳定身份标识核对每人出现次数，允许重排。 -/
@[legal_model] def candidateListUnaltered (recommended published : List String) : Bool :=
  decide (recommended.Perm published)

/-- 若把“调换”也解作位置互换，则要求等序。仅作备选解释对照。 -/
@[legal_model] def candidateListSameOrder (recommended published : List String) : Bool :=
  recommended == published

/-- 第十项第三款：按预选后正式名单的顺序输入得票数，同票可并列。 -/
@[legal_model] def orderedByVotesDesc (votes : List Nat) : Bool :=
  decide (votes.Pairwise (· ≥ ·))

def item10Reading : Interpretation.Reading LawSource.SourceText where
  source := sourceItem10p1
  methods := [.literal, .systematic]
  conclusion := "本模型将第十项第一款理解为发起选民加三人以上附议（至少4人），推荐名额不得超过本选区应选代表名额（1至3名）；选举委员会不得替换、增减候选人，另对照禁止位置互换的严格读法；预选后按得票多少排序。"
  scopeNote := "按一人发起、另三人以上附议理解，4 至 9 人时两文本的门槛判断不同。2015年版《选举法》第29条已有十人联名要求，不据此断定修法时间或法律适用。"
  supporting := [
    ⟨sourceItem8, .relatedProvision, "第八项限定本选区应选代表名额为 1 至 3 名。"⟩,
    ⟨sourceItem10p2, .relatedProvision, "第十项第二款禁止选举委员会调换或增减推荐候选人名单。"⟩,
    ⟨sourceItem10p3, .relatedProvision, "第十项第三款要求预选确定的正式候选人名单按得票多少排序。"⟩,
    ⟨sourceElectoralLaw2020Art30p2, .companionNorm, "2020年《选举法》第30条第2款规定选民十人以上联名推荐代表候选人。"⟩
  ]
  assumptions := ["“每一选民（三人以上附议）”按文义理解为1名发起选民加至少3名附议选民，合计至少4名选民；推荐名额至少为1名。"]

@[legal_model] def item10ModelBinding :=
  LegalModel.mk item10Reading
    (voterNominationValid1983, voterNominationValid2020, candidateListUnaltered, candidateListSameOrder, orderedByVotesDesc)

/-- 第十项第一款推荐名额与选区名额耦合上界定理：在合法选区下，1983年口径有效推荐必然满足 `1 ≤ nominated ≤ seats ≤ 3`。 -/
theorem nomination_1983_bounds (totalVoters seats nominated : Nat)
    (h : voterNominationValid1983 totalVoters seats nominated = true) :
    4 ≤ totalVoters ∧ 1 ≤ nominated ∧ nominated ≤ seats ∧ seats ≤ 3 := by
  unfold voterNominationValid1983 validConstituencySeats at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  omega

/-- 反隐藏跨法谓词分歧定理（第十项第一款 vs 2020年《选举法》第30条第2款）：在选区名额合法（1至3名）且推荐名额未超限时，满足本规定模型而未满足《选举法》模型的联名人数恰好为 4 至 9 人（即1名发起选民加3至8名附议选民）。 -/
theorem nomination_threshold_divergence (totalVoters seats nominated : Nat)
    (hSeats : validConstituencySeats seats = true)
    (hNom : 1 ≤ nominated ∧ nominated ≤ seats) :
    (voterNominationValid1983 totalVoters seats nominated = true ∧
     voterNominationValid2020 totalVoters seats nominated = false) ↔
      4 ≤ totalVoters ∧ totalVoters ≤ 9 := by
  unfold voterNominationValid1983 voterNominationValid2020
  by_cases h4 : 4 ≤ totalVoters <;> by_cases h10 : 10 ≤ totalVoters <;>
    simp [hSeats, hNom.1, hNom.2, h4, h10] <;> omega

/-- 身份口径逐人核验，等长替换、增减重复项均可检出。 -/
theorem candidate_list_unaltered_iff (recommended published : List String) :
    candidateListUnaltered recommended published = true ↔
      ∀ id, recommended.count id = published.count id := by
  simp only [candidateListUnaltered, decide_eq_true_eq, List.perm_iff_count]

theorem candidate_list_same_order_iff (recommended published : List String) :
    candidateListSameOrder recommended published = true ↔ recommended = published := by
  simp [candidateListSameOrder]

theorem candidate_order_divergence :
    candidateListUnaltered ["甲", "乙"] ["乙", "甲"] = true ∧
    candidateListSameOrder ["甲", "乙"] ["乙", "甲"] = false := by decide

theorem ordered_by_votes_desc_iff (votes : List Nat) :
    orderedByVotesDesc votes = true ↔
      ∀ (i j : Nat) (_ : i < votes.length) (_ : j < votes.length), i < j → votes[i] ≥ votes[j] := by
  simp only [orderedByVotesDesc, decide_eq_true_eq, List.pairwise_iff_getElem]

/-! ## 模型回归样例（匿名 example，含正例、临界值与反例） -/

-- 第一、二项：县级与乡级任命机关与指导职权
example : appointingBody .county = .ownLevelStandingCommittee ∧
    appointingBody .township = .countyLevelStandingCommittee ∧
    guidesLowerCommittee .municipalDistrict = true ∧
    guidesLowerCommittee .ethnicTownship = false := by decide

-- 第三项：精神病患者须“不能行使”且“经选举委员会确认”双要件成立，缺一不排除
example : mentalIllnessRightStatus .established .established = .notExercised ∧
    mentalIllnessRightStatus .established .negated = .permitted ∧
    mentalIllnessRightStatus .established .undetermined = .undetermined := by decide

-- 第四项与第五项（二）：未作决定不能补足羁押、诉讼阶段事实
example : detainedSuspensionStatus .established .established .established .established = .suspendedDuringDetention ∧
    detainedSuspensionStatus .established .undetermined .established .negated = .permitted ∧
    detainedSuspensionStatus .established .established .established .undetermined = .undetermined ∧
    detainedSuspensionStatus .undetermined .undetermined .undetermined .negated = .undetermined ∧
    detainedSuspensionStatus .established .established .undetermined .negated = .undetermined ∧
    detainedSuspensionStatus .negated .undetermined .undetermined .negated = .outsideScope ∧
    detainedSuspensionStatus .established .established .negated .negated = .outsideScope ∧
    detainedSuspensionStatus .established .negated .established .established = .outsideScope := by decide

-- 第五项第二款：有期徒刑与被羁押不得返区投票；拘役、拘留、劳动教养可返区投票；管制/取保/监视居住无明文执行机关
example : .returnToOriginalConstituency ∉ specialVotingMethods .fixedTermImprisonmentNoDeprivation ∧
    .returnToOriginalConstituency ∈ specialVotingMethods .criminalDetentionNoDeprivation ∧
    hasExplicitCustodialCoDecisionAgency .publicSurveillanceNoDeprivation = false ∧
    hasExplicitCustodialCoDecisionAgency .bailPendingTrial = false ∧
    hasExplicitCustodialCoDecisionAgency .residentialSurveillance = false := by decide

-- 第六、七项：强制排他 vs 许可选择与未定传播
example : countySeatInCityEmployeeRule .established .established = .countyOnlyMandatory ∧
    townshipResidentHigherOrgEmployeeRule .established .established = .countyOnlyOptional ∧
    countySeatInCityEmployeeRule .established .undetermined = .undetermined := by decide

-- 第八项：选区名额 0、1、3、4 临界点
example : validConstituencySeats 0 = false ∧
    validConstituencySeats 1 = true ∧
    validConstituencySeats 3 = true ∧
    validConstituencySeats 4 = false := by decide

-- 第九项四条件均成立时，第 3 份符合第42条人数上限，第 4 份超限
example : item9ConditionsWithArt42Cap .established .established .established .established 2 = .established ∧
    item9ProxyConditions .established .established .established .established = .established ∧
    item9ConditionsWithArt42Cap .established .established .established .established 3 = .negated := by decide

-- 第十项：3人（不足）均未通过，4人（1+3）与9人触发跨法分歧，10人达到两门槛；超选区名额（4>3）未通过
example : voterNominationValid1983 3 2 2 = false ∧
    voterNominationValid1983 4 2 2 = true ∧
    voterNominationValid2020 4 2 2 = false ∧
    voterNominationValid1983 9 3 3 = true ∧
    voterNominationValid2020 9 3 3 = false ∧
    voterNominationValid2020 10 3 3 = true ∧
    voterNominationValid1983 10 3 4 = false := by decide

example : candidateListUnaltered ["甲", "乙"] ["乙", "甲"] = true ∧
    candidateListUnaltered ["甲", "乙"] ["甲", "丙"] = false ∧
    candidateListUnaltered ["甲", "乙"] ["甲"] = false ∧
    candidateListUnaltered ["甲"] ["甲", "乙"] = false ∧
    candidateListUnaltered ["甲", "乙"] ["甲", "甲"] = false := by decide

-- 第十项第三款：预选按得票多少排序正例与逆序反例
example : orderedByVotesDesc [120, 95, 95, 40] = true ∧
    orderedByVotesDesc [120, 80, 95] = false := by decide

end CnLaw.Semantics.Constitutional.DirectElection
