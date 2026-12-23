import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国煤炭法》第53条、第54条、第55条、第56条、第59条、第63条、第64条、第65条、第66条 · 监督检查、罚款倍数与处罚触发

2016年11月7日第四次修正施行（版本键2016-11-07），
全法共67条。原文逐字核对仓库固定镜像的逐条规范层
（CnLawNational.N.Ecology.S010）。

本专题只核九条：第53条煤炭管理部门和有关部门对
煤矿企业、煤炭经营企业执行煤炭法律、法规情况的
监督检查；第54条监督检查人员熟悉煤炭法律、法规，
掌握有关煤炭专业技术，公正廉洁，秉公执法的四项
要求；第55条监督检查人员了解情况、查阅资料、进入
现场检查的权力与被检查对象提供方便的义务；第56条
监督检查人员要求违反煤炭法律、法规的煤矿企业和
煤炭经营企业依法改正的权力与出示证件的义务；
第59条经明文转引第43条第2款，煤矿企业或者
煤炭经营企业在煤炭产品中掺杂、掺假，以次充好的
违法所得一倍以上五倍以下罚款与刑事责任转致触发；
第63条列举行为的治安管理处罚转致核查入口与
刑事责任转致触发；
第64条煤矿企业管理人员违章指挥、强令职工冒险
作业，发生重大伤亡事故的刑事责任转致触发；第65条
煤矿企业管理人员对煤矿事故隐患不采取措施予以
消除，发生重大伤亡事故的刑事责任转致触发；第66条
煤炭管理部门和有关部门工作人员玩忽职守、徇私
舞弊、滥用职权的行政处分与刑事责任转致触发。

既有登记第57条、第58条、第60条、第61条、第62条
不重证，故本专题不含该五条；第67条施行日期不在
本专题内，不另写本地日期比较。第63条冒号后列举
行为镜像规范层未逐项给出原文，以单一外部事实
入参，待复核补齐列举项后逐项拆分，未编造项文。

金额约定：罚款区间与违法所得以整数分计，档次
含本数；违法所得为负时区间无结果，不编码为零
罚款；违法所得为零时一倍至五倍区间退化为仅含
零。责令停止销售、没收违法所得不在本专题结论
内；监督检查、要求改正、行政处分与转致只核触发
结论。第59条主体限于第43条第2款所列煤矿企业
与煤炭经营企业，两类主体资格逐项独立入参，任一
确立才门控罚款区间与刑事转致，两类均非时两项
不得肯定，身份待核保留未定。第63条第一分量
明确为「依照治安管理处罚法处罚的转致核查入口」，
不是实体治安处罚认定：已构成犯罪时不得读成同一
行为应予治安处罚，实体适用尚须核尚不够刑事处罚
等治安管理处罚法条件，不在本专题结论内。并列
行为与并列主体逐项独立入参，构成犯罪等附加事实
未定时相应结论保留未定，且不污染不依赖该事实的
区间或者触发。
-/

namespace CnLaw.Semantics.Ecology.CoalLaw.SupervisionAndPenalty
open CnLaw CnLaw.Organization

/-- 罚款区间：下限与上限，均以整数分计，含本数。 -/
@[legal_model] structure FineRange where
  floor : Int
  ceiling : Int
  deriving DecidableEq, Repr

/-- 罚款区间与一项触发结论。 -/
@[legal_model] structure FineTriggerResult where
  fine : Option FineRange
  trigger : FactStatus
  deriving DecidableEq, Repr

/-- 两项触发结论。 -/
@[legal_model] structure TwoTriggerResult where
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  deriving DecidableEq, Repr

@[legal_auxiliary "三值析取确证条件，供并列行为独立入参的刻画证明"]
theorem factStatus_or_established_iff (a b : FactStatus) :
    (a.or b) = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.or]

@[legal_auxiliary "三值合取确证条件，供附加事实门控的刻画证明"]
theorem factStatus_and_established_iff (a b : FactStatus) :
    (a.and b) = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.and]

@[legal_auxiliary "三值合取否定条件，供附加事实门控的刻画证明"]
theorem factStatus_and_negated_iff (a b : FactStatus) :
    (a.and b) = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> simp [FactStatus.and]

@[legal_model] def article53 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → TwoTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_010", "2016-11-07"⟩ 53 "1"
        "煤炭管理部门和有关部门依法对煤矿企业和煤炭经营企业执行煤炭法律、法规的情况进行监督检查。"
     methods := [.literal]
     conclusion := "煤炭管理部门或者有关部门依法对煤矿企业执行煤炭法律、法规的情况进行监督检查的触发成立，对煤炭经营企业的监督检查触发亦然，两类企业互不替代。"
     scopeNote := "只核第53条监督检查触发；煤炭管理部门与有关部门、煤矿企业与煤炭经营企业逐项独立入参，监督检查的具体方式不在本结论内。"
     externalFacts := ["是否煤炭管理部门依法进行监督检查",
       "是否有关部门依法进行监督检查",
       "被检查对象是否煤矿企业执行煤炭法律、法规的情况",
       "被检查对象是否煤炭经营企业执行煤炭法律、法规的情况"] },
   fun coalDept relevantDept mine trading => ⟨(coalDept.or relevantDept).and mine, (coalDept.or relevantDept).and trading⟩⟩
theorem article53_established :
    (article53.expected .established .negated .established .negated).firstTrigger = .established ∧
      (article53.expected .negated .established .negated .established).secondTrigger = .established := by
  decide
theorem article53_gates :
    (article53.expected .established .negated .negated .established).firstTrigger = .negated ∧
      (article53.expected .established .negated .negated .established).secondTrigger = .established ∧
      (article53.expected .undetermined .negated .established .established).firstTrigger = .undetermined ∧
      (article53.expected .established .negated .established .undetermined).firstTrigger = .established ∧
      (article53.expected .established .negated .established .undetermined).secondTrigger = .undetermined ∧
      (article53.expected .established .negated .undetermined .negated).firstTrigger = .undetermined ∧
      (article53.expected .established .negated .undetermined .negated).secondTrigger = .negated := by
  decide
theorem article53_firstTrigger_iff (coalDept relevantDept mine trading : FactStatus) :
    (article53.expected coalDept relevantDept mine trading).firstTrigger = .established ↔
      (coalDept = .established ∨ relevantDept = .established) ∧ mine = .established := by
  cases coalDept <;> cases relevantDept <;> cases mine <;> cases trading <;> simp [article53, FactStatus.or, FactStatus.and]
theorem article53_secondTrigger_iff (coalDept relevantDept mine trading : FactStatus) :
    (article53.expected coalDept relevantDept mine trading).secondTrigger = .established ↔
      (coalDept = .established ∨ relevantDept = .established) ∧ trading = .established := by
  cases coalDept <;> cases relevantDept <;> cases mine <;> cases trading <;> simp [article53, FactStatus.or, FactStatus.and]
theorem article53_firstTrigger_negated_iff (coalDept relevantDept mine trading : FactStatus) :
    (article53.expected coalDept relevantDept mine trading).firstTrigger = .negated ↔
      (coalDept = .negated ∧ relevantDept = .negated) ∨ mine = .negated := by
  cases coalDept <;> cases relevantDept <;> cases mine <;> cases trading <;> simp [article53, FactStatus.or, FactStatus.and]
theorem article53_secondTrigger_negated_iff (coalDept relevantDept mine trading : FactStatus) :
    (article53.expected coalDept relevantDept mine trading).secondTrigger = .negated ↔
      (coalDept = .negated ∧ relevantDept = .negated) ∨ trading = .negated := by
  cases coalDept <;> cases relevantDept <;> cases mine <;> cases trading <;> simp [article53, FactStatus.or, FactStatus.and]

@[legal_model] def article54 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_010", "2016-11-07"⟩ 54 "1"
        "煤炭管理部门和有关部门的监督检查人员应当熟悉煤炭法律、法规，掌握有关煤炭专业技术，公正廉洁，秉公执法。"
     methods := [.literal]
     conclusion := "煤炭管理部门和有关部门的监督检查人员应当同时熟悉煤炭法律、法规，掌握有关煤炭专业技术，公正廉洁，秉公执法，四项要求缺一即不满足。"
     scopeNote := "只核第54条监督检查人员四项要求的合取；主体限于煤炭管理部门和有关部门的监督检查人员，四项逐项独立入参，任一未定且其余确立时保留未定。"
     externalFacts := ["监督检查人员是否熟悉煤炭法律、法规",
       "监督检查人员是否掌握有关煤炭专业技术",
       "监督检查人员是否公正廉洁",
       "监督检查人员是否秉公执法"] },
   fun familiar technical incorrupt impartial => (((familiar.and technical).and incorrupt).and impartial)⟩
theorem article54_established :
    article54.expected .established .established .established .established = .established := by
  decide
theorem article54_gates :
    article54.expected .negated .established .established .established = .negated ∧
      article54.expected .undetermined .established .established .established = .undetermined ∧
      article54.expected .established .established .established .negated = .negated := by
  decide
theorem article54_established_iff (familiar technical incorrupt impartial : FactStatus) :
    article54.expected familiar technical incorrupt impartial = .established ↔
      familiar = .established ∧ technical = .established ∧ incorrupt = .established ∧ impartial = .established := by
  cases familiar <;> cases technical <;> cases incorrupt <;> cases impartial <;> simp [article54, FactStatus.and]
theorem article54_negated_iff (familiar technical incorrupt impartial : FactStatus) :
    article54.expected familiar technical incorrupt impartial = .negated ↔
      familiar = .negated ∨ technical = .negated ∨ incorrupt = .negated ∨ impartial = .negated := by
  cases familiar <;> cases technical <;> cases incorrupt <;> cases impartial <;> simp [article54, FactStatus.and]

@[legal_model] def article55Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → TwoTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_010", "2016-11-07"⟩ 55 "1"
        "煤炭管理部门和有关部门的监督检查人员进行监督检查时，有权向煤矿企业、煤炭经营企业或者用户了解有关执行煤炭法律、法规的情况，查阅有关资料，并有权进入现场进行检查。"
     methods := [.literal]
     conclusion := "监督检查人员进行监督检查时，有权向煤矿企业、煤炭经营企业或者用户了解有关执行煤炭法律、法规的情况，并有权查阅有关资料、进入现场进行检查。"
     scopeNote := "只核第55条第1款了解情况与查阅资料、进入现场检查两项权力触发；煤矿企业、煤炭经营企业、用户逐项独立入参，了解情况以三类对象任一确立为要件，查阅与进入现场只以进行监督检查为要件。"
     externalFacts := ["煤炭管理部门和有关部门的监督检查人员是否进行监督检查",
       "了解对象是否煤矿企业",
       "了解对象是否煤炭经营企业",
       "了解对象是否用户"] },
   fun conducting mine trading user => ⟨conducting.and ((mine.or trading).or user), conducting⟩⟩
theorem article55Paragraph1_established :
    (article55Paragraph1.expected .established .established .negated .negated).firstTrigger = .established ∧
      (article55Paragraph1.expected .established .negated .negated .negated).secondTrigger = .established := by
  decide
theorem article55Paragraph1_gates :
    (article55Paragraph1.expected .established .negated .negated .negated).firstTrigger = .negated ∧
      (article55Paragraph1.expected .undetermined .established .negated .negated).firstTrigger = .undetermined ∧
      (article55Paragraph1.expected .negated .established .established .established).secondTrigger = .negated ∧
      (article55Paragraph1.expected .established .negated .negated .undetermined).firstTrigger = .undetermined ∧
      (article55Paragraph1.expected .established .negated .negated .undetermined).secondTrigger = .established ∧
      (article55Paragraph1.expected .undetermined .negated .negated .negated).firstTrigger = .negated ∧
      (article55Paragraph1.expected .undetermined .negated .negated .negated).secondTrigger = .undetermined := by
  decide
theorem article55Paragraph1_firstTrigger_iff (conducting mine trading user : FactStatus) :
    (article55Paragraph1.expected conducting mine trading user).firstTrigger = .established ↔
      conducting = .established ∧
        (mine = .established ∨ trading = .established ∨ user = .established) := by
  cases conducting <;> cases mine <;> cases trading <;> cases user <;> simp [article55Paragraph1, FactStatus.or, FactStatus.and]
theorem article55Paragraph1_secondTrigger_iff (conducting mine trading user : FactStatus) :
    (article55Paragraph1.expected conducting mine trading user).secondTrigger = .established ↔
      conducting = .established := by
  cases conducting <;> cases mine <;> cases trading <;> cases user <;> simp [article55Paragraph1, FactStatus.or, FactStatus.and]
theorem article55Paragraph1_firstTrigger_negated_iff (conducting mine trading user : FactStatus) :
    (article55Paragraph1.expected conducting mine trading user).firstTrigger = .negated ↔
      conducting = .negated ∨
        (mine = .negated ∧ trading = .negated ∧ user = .negated) := by
  cases conducting <;> cases mine <;> cases trading <;> cases user <;> simp [article55Paragraph1, FactStatus.or, FactStatus.and]
theorem article55Paragraph1_secondTrigger_negated_iff (conducting mine trading user : FactStatus) :
    (article55Paragraph1.expected conducting mine trading user).secondTrigger = .negated ↔
      conducting = .negated := by
  cases conducting <;> cases mine <;> cases trading <;> cases user <;> simp [article55Paragraph1, FactStatus.or, FactStatus.and]

@[legal_model] def article55Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_010", "2016-11-07"⟩ 55 "2"
        "煤矿企业、煤炭经营企业和用户对依法执行监督检查任务的煤炭管理部门和有关部门的监督检查人员应当提供方便。"
     methods := [.literal]
     conclusion := "煤矿企业、煤炭经营企业和用户对依法执行监督检查任务的监督检查人员应当提供方便。"
     scopeNote := "只核第55条第2款提供方便义务触发；煤矿企业、煤炭经营企业、用户逐项独立入参，依法执行监督检查任务为合取要件。"
     externalFacts := ["是否煤矿企业",
       "是否煤炭经营企业",
       "是否用户",
       "监督检查人员是否依法执行监督检查任务"] },
   fun mine trading user lawfulTask => ((mine.or trading).or user).and lawfulTask⟩
theorem article55Paragraph2_established :
    article55Paragraph2.expected .established .negated .negated .established = .established ∧
      article55Paragraph2.expected .negated .negated .established .established = .established := by
  decide
theorem article55Paragraph2_gates :
    article55Paragraph2.expected .established .negated .negated .negated = .negated ∧
      article55Paragraph2.expected .established .negated .negated .undetermined = .undetermined ∧
      article55Paragraph2.expected .negated .negated .negated .established = .negated := by
  decide
theorem article55Paragraph2_established_iff (mine trading user lawfulTask : FactStatus) :
    article55Paragraph2.expected mine trading user lawfulTask = .established ↔
      (mine = .established ∨ trading = .established ∨ user = .established) ∧ lawfulTask = .established := by
  cases mine <;> cases trading <;> cases user <;> cases lawfulTask <;> simp [article55Paragraph2, FactStatus.or, FactStatus.and]
theorem article55Paragraph2_negated_iff (mine trading user lawfulTask : FactStatus) :
    article55Paragraph2.expected mine trading user lawfulTask = .negated ↔
      (mine = .negated ∧ trading = .negated ∧ user = .negated) ∨ lawfulTask = .negated := by
  cases mine <;> cases trading <;> cases user <;> cases lawfulTask <;> simp [article55Paragraph2, FactStatus.or, FactStatus.and]

@[legal_model] def article56Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_010", "2016-11-07"⟩ 56 "1"
        "煤炭管理部门和有关部门的监督检查人员对煤矿企业和煤炭经营企业违反煤炭法律、法规的行为，有权要求其依法改正。"
     methods := [.literal]
     conclusion := "监督检查人员对煤矿企业或者煤炭经营企业违反煤炭法律、法规的行为，有权要求其依法改正。"
     scopeNote := "只核第56条第1款要求依法改正的权力触发；煤矿企业与煤炭经营企业的违反行为逐项独立入参，主体限于煤炭管理部门和有关部门的监督检查人员。"
     externalFacts := ["煤矿企业是否有违反煤炭法律、法规的行为",
       "煤炭经营企业是否有违反煤炭法律、法规的行为",
       "是否煤炭管理部门和有关部门的监督检查人员"] },
   fun mineViolation tradingViolation inspector => (mineViolation.or tradingViolation).and inspector⟩
theorem article56Paragraph1_established :
    article56Paragraph1.expected .established .negated .established = .established ∧
      article56Paragraph1.expected .negated .established .established = .established := by
  decide
theorem article56Paragraph1_gates :
    article56Paragraph1.expected .established .negated .negated = .negated ∧
      article56Paragraph1.expected .established .negated .undetermined = .undetermined ∧
      article56Paragraph1.expected .negated .negated .established = .negated := by
  decide
theorem article56Paragraph1_established_iff (mineViolation tradingViolation inspector : FactStatus) :
    article56Paragraph1.expected mineViolation tradingViolation inspector = .established ↔
      (mineViolation = .established ∨ tradingViolation = .established) ∧ inspector = .established := by
  cases mineViolation <;> cases tradingViolation <;> cases inspector <;> simp [article56Paragraph1, FactStatus.or, FactStatus.and]
theorem article56Paragraph1_negated_iff (mineViolation tradingViolation inspector : FactStatus) :
    article56Paragraph1.expected mineViolation tradingViolation inspector = .negated ↔
      (mineViolation = .negated ∧ tradingViolation = .negated) ∨ inspector = .negated := by
  cases mineViolation <;> cases tradingViolation <;> cases inspector <;> simp [article56Paragraph1, FactStatus.or, FactStatus.and]

@[legal_model] def article56Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_010", "2016-11-07"⟩ 56 "2"
        "煤炭管理部门和有关部门的监督检查人员进行监督检查时，应当出示证件。"
     methods := [.literal]
     conclusion := "煤炭管理部门和有关部门的监督检查人员进行监督检查时，应当出示证件。"
     scopeNote := "只核第56条第2款出示证件义务触发；主体与进行监督检查逐项独立入参，未进行监督检查时本款义务不触发。"
     externalFacts := ["是否煤炭管理部门和有关部门的监督检查人员",
       "是否进行监督检查"] },
   fun inspector conducting => (inspector.and conducting)⟩
theorem article56Paragraph2_established :
    article56Paragraph2.expected .established .established = .established := by
  decide
theorem article56Paragraph2_gates :
    article56Paragraph2.expected .negated .established = .negated ∧
      article56Paragraph2.expected .undetermined .established = .undetermined ∧
      article56Paragraph2.expected .established .negated = .negated := by
  decide
theorem article56Paragraph2_established_iff (inspector conducting : FactStatus) :
    article56Paragraph2.expected inspector conducting = .established ↔
      inspector = .established ∧ conducting = .established := by
  cases inspector <;> cases conducting <;> simp [article56Paragraph2, FactStatus.and]
theorem article56Paragraph2_negated_iff (inspector conducting : FactStatus) :
    article56Paragraph2.expected inspector conducting = .negated ↔
      inspector = .negated ∨ conducting = .negated := by
  cases inspector <;> cases conducting <;> simp [article56Paragraph2, FactStatus.and]

@[legal_model] def article59 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → Int → FactStatus → FineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_010", "2016-11-07"⟩ 59 "1"
        "违反本法第四十三条的规定，在煤炭产品中掺杂、掺假，以次充好的，责令停止销售，没收违法所得，并处违法所得一倍以上五倍以下的罚款；构成犯罪的，由司法机关依法追究刑事责任。"
     methods := [.literal]
     conclusion := "煤矿企业或者煤炭经营企业违反第43条第2款规定，在煤炭产品中掺杂、掺假或者以次充好的，并处违法所得一倍以上五倍以下罚款；构成犯罪的，触发由司法机关依法追究刑事责任。两类企业均非者不据本条肯定罚款区间与刑事转致，身份待核保留未定。"
     scopeNote := "只核第59条罚款区间与刑事责任转致触发；第59条经明文转引第43条第2款，主体限煤矿企业与煤炭经营企业，两类主体资格逐项独立入参，任一确立才门控两项结论，两类均非时两项不得肯定、身份待核保留未定；责令停止销售、没收违法所得不在本结论内；掺杂、掺假、以次充好逐项独立入参，违法所得以整数分计，为负时区间无结果，为零时区间退化为仅含零，构成犯罪未定不污染罚款区间。"
     supporting := [⟨.inEdition ⟨"cn_07_010", "2016-11-07"⟩ 43 "2"
        "煤矿企业和煤炭经营企业不得在煤炭中掺杂、掺假，以次充好。",
        .relatedProvision, "第59条明文转引第43条，主体限煤矿企业与煤炭经营企业。"⟩]
     externalFacts := ["行为人是否煤矿企业",
       "行为人是否煤炭经营企业",
       "是否在煤炭产品中掺杂",
       "是否在煤炭产品中掺假",
       "是否在煤炭产品中以次充好",
       "违法所得（整数分）",
       "是否构成犯罪"] },
   fun mineEnterprise tradingEnterprise adulterate fake inferior gain crime =>
     ⟨match ((mineEnterprise.or tradingEnterprise).and ((adulterate.or fake).or inferior)) with
        | .established => if 0 ≤ gain then some ⟨gain, 5 * gain⟩ else none
        | _ => none,
      ((mineEnterprise.or tradingEnterprise).and ((adulterate.or fake).or inferior)).and crime⟩⟩
theorem article59_established :
    (article59.expected .negated .established .negated .established .negated 100 .established).fine = some ⟨100, 500⟩ ∧
      (article59.expected .negated .established .negated .established .negated 100 .established).trigger = .established ∧
      (article59.expected .established .negated .negated .negated .established 0 .established).fine = some ⟨0, 0⟩ ∧
      (article59.expected .established .negated .established .negated .negated 1 .negated).fine = some ⟨1, 5⟩ := by
  decide
theorem article59_gates :
    (article59.expected .negated .negated .negated .established .negated 100 .established).fine = none ∧
      (article59.expected .negated .negated .negated .established .negated 100 .established).trigger = .negated ∧
      (article59.expected .undetermined .negated .negated .established .negated 100 .established).fine = none ∧
      (article59.expected .undetermined .negated .negated .established .negated 100 .established).trigger = .undetermined ∧
      (article59.expected .established .negated .negated .established .negated 100 .undetermined).fine = some ⟨100, 500⟩ ∧
      (article59.expected .established .negated .negated .established .negated 100 .undetermined).trigger = .undetermined ∧
      (article59.expected .established .negated .established .negated .negated (-1) .established).fine = none ∧
      (article59.expected .established .negated .established .negated .negated (-1) .established).trigger = .established ∧
      (article59.expected .established .negated .negated .negated .negated 100 .established).fine = none ∧
      (article59.expected .established .negated .undetermined .negated .negated 100 .established).fine = none := by
  decide
theorem article59_fine_characterization
    (mineEnterprise tradingEnterprise adulterate fake inferior : FactStatus) (gain : Int)
    (crime : FactStatus) (range : FineRange) :
    (article59.expected mineEnterprise tradingEnterprise adulterate fake inferior gain crime).fine =
        some range ↔
      (mineEnterprise = .established ∨ tradingEnterprise = .established) ∧
        (adulterate = .established ∨ fake = .established ∨ inferior = .established) ∧
        0 ≤ gain ∧ range = ⟨gain, 5 * gain⟩ := by
  have key : ((mineEnterprise.or tradingEnterprise).and
        ((adulterate.or fake).or inferior)) = .established ↔
      (mineEnterprise = .established ∨ tradingEnterprise = .established) ∧
        ((adulterate = .established ∨ fake = .established) ∨
          inferior = .established) := by
    rw [factStatus_and_established_iff, factStatus_or_established_iff,
      factStatus_or_established_iff, factStatus_or_established_iff]
  show (match ((mineEnterprise.or tradingEnterprise).and
        ((adulterate.or fake).or inferior)) with
      | .established => if 0 ≤ gain then some ⟨gain, 5 * gain⟩ else none
      | _ => none) = some range ↔ _
  cases hviol : ((mineEnterprise.or tradingEnterprise).and
      ((adulterate.or fake).or inferior)) with
  | established =>
      have hsub := key.mp hviol
      by_cases hg : 0 ≤ gain
      · show (if 0 ≤ gain then some ⟨gain, 5 * gain⟩ else none) = some range ↔ _
        simp only [hg, ↓reduceIte]
        constructor
        · intro h
          exact ⟨hsub.1, by cases hsub.2 with
            | inl h2 => cases h2 with
              | inl h2 => exact Or.inl h2
              | inr h2 => exact Or.inr (Or.inl h2)
            | inr h2 => exact Or.inr (Or.inr h2), trivial, by
            injection h with h'; exact h'.symm⟩
        · rintro ⟨-, -, -, rfl⟩
          rfl
      · show (if 0 ≤ gain then some ⟨gain, 5 * gain⟩ else none) = some range ↔ _
        simp [hg]
  | negated =>
      show none = some range ↔ _
      simp only [reduceCtorEq, false_iff]
      rintro ⟨h1, h2, -, -⟩
      have hest := key.mpr ⟨h1, by cases h2 with
        | inl h2 => exact Or.inl (Or.inl h2)
        | inr h2 => cases h2 with
          | inl h2 => exact Or.inl (Or.inr h2)
          | inr h2 => exact Or.inr h2⟩
      rw [hviol] at hest
      exact absurd hest (by decide)
  | undetermined =>
      show none = some range ↔ _
      simp only [reduceCtorEq, false_iff]
      rintro ⟨h1, h2, -, -⟩
      have hest := key.mpr ⟨h1, by cases h2 with
        | inl h2 => exact Or.inl (Or.inl h2)
        | inr h2 => cases h2 with
          | inl h2 => exact Or.inl (Or.inr h2)
          | inr h2 => exact Or.inr h2⟩
      rw [hviol] at hest
      exact absurd hest (by decide)
theorem article59_trigger_iff
    (mineEnterprise tradingEnterprise adulterate fake inferior : FactStatus) (gain : Int)
    (crime : FactStatus) :
    (article59.expected mineEnterprise tradingEnterprise adulterate fake inferior gain crime).trigger =
        .established ↔
      (mineEnterprise = .established ∨ tradingEnterprise = .established) ∧
        (adulterate = .established ∨ fake = .established ∨ inferior = .established) ∧
        crime = .established := by
  show (((mineEnterprise.or tradingEnterprise).and
      ((adulterate.or fake).or inferior)).and crime) = .established ↔ _
  rw [factStatus_and_established_iff, factStatus_and_established_iff,
    factStatus_or_established_iff, factStatus_or_established_iff,
    factStatus_or_established_iff]
  constructor
  · rintro ⟨⟨h1, (h2 | h2) | h2⟩, h3⟩
    · exact ⟨h1, Or.inl h2, h3⟩
    · exact ⟨h1, Or.inr (Or.inl h2), h3⟩
    · exact ⟨h1, Or.inr (Or.inr h2), h3⟩
  · rintro ⟨h1, h2 | (h2 | h2), h3⟩
    · exact ⟨⟨h1, Or.inl (Or.inl h2)⟩, h3⟩
    · exact ⟨⟨h1, Or.inl (Or.inr h2)⟩, h3⟩
    · exact ⟨⟨h1, Or.inr h2⟩, h3⟩
theorem article59_trigger_negated_iff
    (mineEnterprise tradingEnterprise adulterate fake inferior : FactStatus) (gain : Int)
    (crime : FactStatus) :
    (article59.expected mineEnterprise tradingEnterprise adulterate fake inferior gain crime).trigger =
        .negated ↔
      (mineEnterprise = .negated ∧ tradingEnterprise = .negated) ∨
        (adulterate = .negated ∧ fake = .negated ∧ inferior = .negated) ∨
        crime = .negated := by
  show (((mineEnterprise.or tradingEnterprise).and
      ((adulterate.or fake).or inferior)).and crime) = .negated ↔ _
  rw [factStatus_and_negated_iff, factStatus_and_negated_iff,
    FactStatus.or_eq_negated_iff, FactStatus.or_eq_negated_iff,
    FactStatus.or_eq_negated_iff]
  constructor
  · intro h
    cases h with
    | inl h =>
        cases h with
        | inl h => exact Or.inl h
        | inr h => exact Or.inr (Or.inl ⟨h.1.1, h.1.2, h.2⟩)
    | inr h => exact Or.inr (Or.inr h)
  · intro h
    cases h with
    | inl h => exact Or.inl (Or.inl h)
    | inr h =>
        cases h with
        | inl h => exact Or.inl (Or.inr ⟨⟨h.1, h.2.1⟩, h.2.2⟩)
        | inr h => exact Or.inr h

@[legal_model] def article63 :
    LegalModel (FactStatus → FactStatus → TwoTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_010", "2016-11-07"⟩ 63 "1"
        "有下列行为之一的，由公安机关依照治安管理处罚法的有关规定处罚；构成犯罪的，由司法机关依法追究刑事责任："
     methods := [.literal]
     conclusion := "有列举行为之一的，第一分量仅为依照治安管理处罚法处罚的转致核查入口，提示由公安机关依照治安管理处罚法的有关规定核查处罚适用，不是实体治安处罚认定；已构成犯罪时不得据此读成同一行为应予治安处罚，实体适用尚须核尚不够刑事处罚等治安管理处罚法条件。构成犯罪的，第二分量触发由司法机关依法追究刑事责任。"
     scopeNote := "只核第63条治安管理处罚转致核查入口与刑事责任转致触发；第一分量明确为转致核查入口而非实体治安处罚认定，已构成犯罪时不肯定同一行为应予治安处罚，尚不够刑事处罚等实体条件不在本结论内；冒号后列举行为镜像规范层未逐项给出原文，以单一外部事实入参，构成犯罪未定不污染转致核查入口。"
     externalFacts := ["是否有第63条列举行为之一（第一分量仅为治安管理处罚转致核查入口）",
       "是否构成犯罪"] },
   fun listedAct crime => ⟨listedAct, listedAct.and crime⟩⟩
theorem article63_established :
    (article63.expected .established .negated).firstTrigger = .established ∧
      (article63.expected .established .established).secondTrigger = .established := by
  decide
theorem article63_gates :
    (article63.expected .negated .established).firstTrigger = .negated ∧
      (article63.expected .established .undetermined).firstTrigger = .established ∧
      (article63.expected .established .undetermined).secondTrigger = .undetermined ∧
      (article63.expected .established .established).firstTrigger = .established ∧
      (article63.expected .undetermined .established).firstTrigger = .undetermined ∧
      (article63.expected .undetermined .established).secondTrigger = .undetermined ∧
      (article63.expected .undetermined .negated).firstTrigger = .undetermined ∧
      (article63.expected .undetermined .negated).secondTrigger = .negated := by
  decide
theorem article63_firstTrigger_iff (listedAct crime : FactStatus) :
    (article63.expected listedAct crime).firstTrigger = .established ↔
      listedAct = .established := by
  cases listedAct <;> cases crime <;> simp [article63, FactStatus.and]
theorem article63_secondTrigger_iff (listedAct crime : FactStatus) :
    (article63.expected listedAct crime).secondTrigger = .established ↔
      listedAct = .established ∧ crime = .established := by
  cases listedAct <;> cases crime <;> simp [article63, FactStatus.and]
theorem article63_firstTrigger_negated_iff (listedAct crime : FactStatus) :
    (article63.expected listedAct crime).firstTrigger = .negated ↔
      listedAct = .negated := by
  cases listedAct <;> cases crime <;> simp [article63, FactStatus.and]
theorem article63_secondTrigger_negated_iff (listedAct crime : FactStatus) :
    (article63.expected listedAct crime).secondTrigger = .negated ↔
      listedAct = .negated ∨ crime = .negated := by
  cases listedAct <;> cases crime <;> simp [article63, FactStatus.and]

@[legal_model] def article64 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_010", "2016-11-07"⟩ 64 "1"
        "煤矿企业的管理人员违章指挥、强令职工冒险作业，发生重大伤亡事故的，依照刑法有关规定追究刑事责任。"
     methods := [.literal]
     conclusion := "煤矿企业的管理人员违章指挥或者强令职工冒险作业，发生重大伤亡事故的，触发依照刑法有关规定追究刑事责任。"
     scopeNote := "只核第64条刑事责任转致触发；违章指挥与强令职工冒险作业逐项独立入参，主体限于煤矿企业的管理人员，发生重大伤亡事故为合取要件。"
     externalFacts := ["煤矿企业的管理人员是否违章指挥",
       "煤矿企业的管理人员是否强令职工冒险作业",
       "是否发生重大伤亡事故"] },
   fun command forceRisk accident => (command.or forceRisk).and accident⟩
theorem article64_established :
    article64.expected .established .negated .established = .established ∧
      article64.expected .negated .established .established = .established := by
  decide
theorem article64_gates :
    article64.expected .established .negated .negated = .negated ∧
      article64.expected .established .negated .undetermined = .undetermined ∧
      article64.expected .negated .negated .established = .negated := by
  decide
theorem article64_established_iff (command forceRisk accident : FactStatus) :
    article64.expected command forceRisk accident = .established ↔
      (command = .established ∨ forceRisk = .established) ∧ accident = .established := by
  cases command <;> cases forceRisk <;> cases accident <;> simp [article64, FactStatus.or, FactStatus.and]
theorem article64_negated_iff (command forceRisk accident : FactStatus) :
    article64.expected command forceRisk accident = .negated ↔
      (command = .negated ∧ forceRisk = .negated) ∨ accident = .negated := by
  cases command <;> cases forceRisk <;> cases accident <;> simp [article64, FactStatus.or, FactStatus.and]

@[legal_model] def article65 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_010", "2016-11-07"⟩ 65 "1"
        "煤矿企业的管理人员对煤矿事故隐患不采取措施予以消除，发生重大伤亡事故的，依照刑法有关规定追究刑事责任。"
     methods := [.literal]
     conclusion := "煤矿企业的管理人员对煤矿事故隐患不采取措施予以消除，发生重大伤亡事故的，触发依照刑法有关规定追究刑事责任。"
     scopeNote := "只核第65条刑事责任转致触发；主体、煤矿事故隐患、不采取措施予以消除、发生重大伤亡事故逐项独立入参，四项合取缺一不触发。"
     externalFacts := ["是否煤矿企业的管理人员",
       "是否存在煤矿事故隐患",
       "是否不采取措施予以消除",
       "是否发生重大伤亡事故"] },
   fun manager hiddenDanger noMeasures accident => (((manager.and hiddenDanger).and noMeasures).and accident)⟩
theorem article65_established :
    article65.expected .established .established .established .established = .established := by
  decide
theorem article65_gates :
    article65.expected .negated .established .established .established = .negated ∧
      article65.expected .undetermined .established .established .established = .undetermined ∧
      article65.expected .established .established .established .negated = .negated := by
  decide
theorem article65_established_iff (manager hiddenDanger noMeasures accident : FactStatus) :
    article65.expected manager hiddenDanger noMeasures accident = .established ↔
      manager = .established ∧ hiddenDanger = .established ∧ noMeasures = .established ∧ accident = .established := by
  cases manager <;> cases hiddenDanger <;> cases noMeasures <;> cases accident <;> simp [article65, FactStatus.and]
theorem article65_negated_iff (manager hiddenDanger noMeasures accident : FactStatus) :
    article65.expected manager hiddenDanger noMeasures accident = .negated ↔
      manager = .negated ∨ hiddenDanger = .negated ∨ noMeasures = .negated ∨ accident = .negated := by
  cases manager <;> cases hiddenDanger <;> cases noMeasures <;> cases accident <;> simp [article65, FactStatus.and]

@[legal_model] def article66 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → TwoTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_010", "2016-11-07"⟩ 66 "1"
        "煤炭管理部门和有关部门的工作人员玩忽职守、徇私舞弊、滥用职权的，依法给予行政处分；构成犯罪的，由司法机关依法追究刑事责任。"
     methods := [.literal]
     conclusion := "煤炭管理部门和有关部门的工作人员玩忽职守、徇私舞弊或者滥用职权的，触发依法给予行政处分；构成犯罪的，触发由司法机关依法追究刑事责任。"
     scopeNote := "只核第66条行政处分与刑事责任转致触发；玩忽职守、徇私舞弊、滥用职权逐项独立入参，主体限于煤炭管理部门和有关部门的工作人员，构成犯罪未定不污染行政处分触发。"
     externalFacts := ["煤炭管理部门和有关部门的工作人员是否玩忽职守",
       "煤炭管理部门和有关部门的工作人员是否徇私舞弊",
       "煤炭管理部门和有关部门的工作人员是否滥用职权",
       "是否构成犯罪"] },
   fun neglect favoritism abuse crime => ⟨(neglect.or favoritism).or abuse, ((neglect.or favoritism).or abuse).and crime⟩⟩
theorem article66_established :
    (article66.expected .established .negated .negated .negated).firstTrigger = .established ∧
      (article66.expected .negated .negated .established .established).secondTrigger = .established := by
  decide
theorem article66_gates :
    (article66.expected .negated .negated .negated .established).firstTrigger = .negated ∧
      (article66.expected .established .negated .negated .undetermined).firstTrigger = .established ∧
      (article66.expected .established .negated .negated .undetermined).secondTrigger = .undetermined ∧
      (article66.expected .negated .established .negated .undetermined).firstTrigger = .established ∧
      (article66.expected .negated .established .negated .undetermined).secondTrigger = .undetermined ∧
      (article66.expected .negated .negated .undetermined .negated).firstTrigger = .undetermined ∧
      (article66.expected .negated .negated .undetermined .negated).secondTrigger = .negated := by
  decide
theorem article66_firstTrigger_iff (neglect favoritism abuse crime : FactStatus) :
    (article66.expected neglect favoritism abuse crime).firstTrigger = .established ↔
      neglect = .established ∨ favoritism = .established ∨ abuse = .established := by
  cases neglect <;> cases favoritism <;> cases abuse <;> cases crime <;> simp [article66, FactStatus.or, FactStatus.and]
theorem article66_secondTrigger_iff (neglect favoritism abuse crime : FactStatus) :
    (article66.expected neglect favoritism abuse crime).secondTrigger = .established ↔
      (neglect = .established ∨ favoritism = .established ∨ abuse = .established) ∧
        crime = .established := by
  cases neglect <;> cases favoritism <;> cases abuse <;> cases crime <;> simp [article66, FactStatus.or, FactStatus.and]
theorem article66_firstTrigger_negated_iff (neglect favoritism abuse crime : FactStatus) :
    (article66.expected neglect favoritism abuse crime).firstTrigger = .negated ↔
      neglect = .negated ∧ favoritism = .negated ∧ abuse = .negated := by
  cases neglect <;> cases favoritism <;> cases abuse <;> cases crime <;> simp [article66, FactStatus.or, FactStatus.and]
theorem article66_secondTrigger_negated_iff (neglect favoritism abuse crime : FactStatus) :
    (article66.expected neglect favoritism abuse crime).secondTrigger = .negated ↔
      (neglect = .negated ∧ favoritism = .negated ∧ abuse = .negated) ∨
        crime = .negated := by
  cases neglect <;> cases favoritism <;> cases abuse <;> cases crime <;> simp [article66, FactStatus.or, FactStatus.and]
