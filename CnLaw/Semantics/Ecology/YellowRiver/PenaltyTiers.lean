import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国黄河保护法》第109条、第110条、第112条至第115条、第117条、第118条 · 罚款档次与处罚触发

2022年10月30日通过，2023年4月1日起施行
（版本键2023-04-01），全法共122条。原文逐字核对
仓库固定镜像的逐条规范层
（CnLawNational.N.Ecology.S022）。

本专题只核八条：第109条岸线管控范围内新建、
扩建化工园区或者化工项目，干流或者重要支流
岸线管控范围内新建、扩建尾矿库或者非以提升
安全水平、生态环境保护水平为目的改建尾矿库
（第26条第2款例外目的改建除外），以及违反
生态环境准入清单生产建设等三类行为的单位与
责任人员罚款、逾期强制拆除或者代为恢复原状
与责令关闭触发；第110条达到禁垦坡度（含恰达）陡坡开垦按面积可罚、
损坏或者擅自占用淤地坝罚款、水土流失未治理
或者治理不符合标准的单位与个人罚款；第112条
禁渔期生产性捕捞、开放水域养殖投放外来物种
等种质资源、特定水库库区网箱围网拦河拉网养殖
的罚款；第113条未经批准擅自取水或者未依照
批准条件取水的罚款与吊销取水许可证触发；
第114条用水超过强制性用水定额未按期实施节水
技术改造的罚款与吊销触发；第115条未安装在线
计量设施、在线计量设施不合格或者运行不正常
的罚款与吊销触发；第117条水库管理单位不执行
水沙调度指令的罚款与处分触发；第118条河道、
湖泊管理范围内妨碍行洪等四类行为的罚款与
逾期强制拆除或者代为恢复原状触发。

既有登记第13、26、46、49、50、51、54、55、
111、116条不重证，故本专题不含第111、116条；
第108条处分列举、第119条侵权责任、第120条
刑事责任、第121条用语含义与第122条施行日期
不在本专题内，不另写本地日期比较。第109条与
第118条冒号后列举行为镜像规范层在条件字段
逐项给出、引文止于冒号，本专题按条件字段逐项
独立入参并明示待复核。

金额约定：罚款区间以整数分计，档次含本数。
条文只写「处……以下」而未明定下限的必罚档
（第112条第2、3款普通档、第115条第2款），
区间下限零只是数值包络，不表示可以不罚或者
零元可罚，不罚须另有法定依据，本专题亦不
推定法定最低额；区间字段
zeroMeansMayNotImpose 为假锁定此义。条文写
「可以处」「可以按面积处」的裁量档（第110条
第1款、第110条第3款个人档、第114条普通档）
下限为零且该字段为真，表示可以不处或者处
零至上限。第110条第1款开垦
面积以百分之一平方米整数计、每平方米罚款
上限以分计，面积为零无区间，不编码为零罚款；主体以三态入参区分单位与个人，未定
时区间无结果。责令停止、责令限期治理或者
整改、限期拆除恢复原状、没收不在本专题结论
内（没收与拆除只核触发）；强制拆除、代为治理
或者恢复原状、代为捕回、责令关闭、吊销取水
许可证与处分只核触发或者资格，报经批准程序
不在结论内。并列行为、并列主体逐项独立入参；
情节严重、造成严重后果、逾期等附加事实未定
时，可能影响的区间无结果、相应触发保留未定，
且不污染不依赖该事实的区间或者触发。
-/

namespace CnLaw.Semantics.Ecology.YellowRiver.PenaltyTiers
open CnLaw CnLaw.Organization

/-- 罚款区间：下限与上限，均以整数分计，含本数。
zeroMeansMayNotImpose 为真仅用于条文明写「可以处」
的裁量档，表示零下限授权可以不处；必罚档该字段
为假，其中下限为零者只是条文未明定下限时的数值
包络，不表示可以不罚或者零元可罚。 -/
@[legal_model] structure FineRange where
  floor : Int
  ceiling : Int
  zeroMeansMayNotImpose : Bool
  deriving DecidableEq, Repr

/-- 罚款区间与一项触发结论。 -/
@[legal_model] structure FineTriggerResult where
  fine : Option FineRange
  trigger : FactStatus
  deriving DecidableEq, Repr

/-- 两项罚款区间与一项触发结论。 -/
@[legal_model] structure TwoFineTriggerResult where
  fine : Option FineRange
  secondFine : Option FineRange
  trigger : FactStatus
  deriving DecidableEq, Repr

/-- 两项罚款区间与两项触发结论。 -/
@[legal_model] structure TwoFineTwoTriggerResult where
  fine : Option FineRange
  secondFine : Option FineRange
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

@[legal_auxiliary "三值析取否定条件，供并列行为否定刻画证明"]
theorem factStatus_or_negated_iff (a b : FactStatus) :
    (a.or b) = .negated ↔ a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> simp [FactStatus.or]

@[legal_auxiliary "三值合取否定条件，供合取要件否定刻画证明"]
theorem factStatus_and_negated_iff (a b : FactStatus) :
    (a.and b) = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> simp [FactStatus.and]

@[legal_auxiliary "三值否定确证条件，供例外目的门控的刻画证明"]
theorem factStatus_not_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> simp [FactStatus.not]

@[legal_auxiliary "三值否定否定条件，供例外目的门控的刻画证明"]
theorem factStatus_not_negated_iff (a : FactStatus) :
    a.not = .negated ↔ a = .established := by
  cases a <;> simp [FactStatus.not]

@[legal_model] def article109 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus → TwoFineTwoTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_022", "2023-04-01"⟩ 109 "1"
        "违反本法规定，有下列行为之一的，由地方人民政府生态环境、自然资源等主管部门按照职责分工，责令停止违法行为，限期拆除或者恢复原状，处五十万元以上五百万元以下罚款，对直接负责的主管人员和其他直接责任人员处五万元以上十万元以下罚款；逾期不拆除或者不恢复原状的，强制拆除或者代为恢复原状，所需费用由违法者承担；情节严重的，报经有批准权的人民政府批准，责令关闭："
     supporting := [⟨.inEdition ⟨"cn_07_022", "2023-04-01"⟩ 26 "2"
        "禁止在黄河干支流岸线管控范围内新建、扩建化工园区和化工项目。禁止在黄河干流岸线和重要支流岸线的管控范围内新建、改建、扩建尾矿库；但是以提升安全水平、生态环境保护水平为目的的改建除外。",
        .relatedProvision,
        "第109条列举行为的禁止内容与尾矿库改建例外目的依第26条第2款核定。"⟩]
     methods := [.literal, .systematic]
     conclusion := "有第109条列举行为之一的，处五十万元以上五百万元以下罚款，对直接负责的主管人员和其他直接责任人员处五万元以上十万元以下罚款；逾期不拆除或者不恢复原状的，触发强制拆除或者代为恢复原状；情节严重的，触发责令关闭资格。尾矿库仅以提升安全水平、生态环境保护水平为目的改建且无其他列举行为的，不依本条处罚，强制拆除与责令关闭触发均否定。"
     scopeNote := "只核第109条两项罚款区间与强制拆除、责令关闭触发；化工新建扩建、尾矿库新建扩建、尾矿库改建、改建是否以提升安全水平与生态环境保护水平为目的、违反准入清单逐项独立入参，例外目的改建不构成尾矿库违法，目的未明且仅有改建时两档待核无区间、触发保留相应三态，其他列举行为独立成立时仍按该行为处理；列举行为按镜像条件字段逐项入参、引文止于冒号，第26条第2款为支撑引文，责令停止、限期拆除恢复原状、所需费用与报经批准程序不在本结论内。"
     externalFacts := ["是否在黄河干支流岸线管控范围内新建、扩建化工园区或者化工项目",
       "是否在黄河干流岸线或者重要支流岸线的管控范围内新建、扩建尾矿库",
       "是否在黄河干流岸线或者重要支流岸线的管控范围内改建尾矿库",
       "改建尾矿库是否以提升安全水平、生态环境保护水平为目的",
       "是否违反生态环境准入清单规定进行生产建设活动",
       "是否逾期不拆除或者不恢复原状",
       "是否情节严重"] },
   fun chemical tailingsNewExpand tailingsRebuild rebuildPurpose accessList overdue serious =>
     let tailingsViolation :=
       tailingsNewExpand.or (tailingsRebuild.and rebuildPurpose.not)
     let conduct := (chemical.or tailingsViolation).or accessList
     ⟨match conduct with
      | .established => some ⟨50000000, 500000000, false⟩
      | _ => none,
      match conduct with
      | .established => some ⟨5000000, 10000000, false⟩
      | _ => none,
      conduct.and overdue, conduct.and serious⟩⟩

theorem article109_established :
    (article109.expected .established .negated .negated .negated .negated .negated
        .negated).fine = some ⟨50000000, 500000000, false⟩ ∧
      (article109.expected .negated .established .negated .negated .negated .established
          .established).secondFine = some ⟨5000000, 10000000, false⟩ ∧
      (article109.expected .negated .negated .established .negated .negated .established
          .established).fine = some ⟨50000000, 500000000, false⟩ ∧
      (article109.expected .negated .negated .established .negated .negated .established
          .established).firstTrigger = .established ∧
      (article109.expected .negated .negated .established .negated .negated .established
          .established).secondTrigger = .established ∧
      (article109.expected .negated .negated .negated .negated .established .negated
          .negated).fine = some ⟨50000000, 500000000, false⟩ := by
  decide
theorem article109_gates :
    (article109.expected .negated .negated .negated .negated .negated .established
        .established).fine = none ∧
      (article109.expected .established .undetermined .negated .negated .negated
          .undetermined .negated).fine = some ⟨50000000, 500000000, false⟩ ∧
      (article109.expected .established .undetermined .negated .negated .negated
          .undetermined .negated).firstTrigger = .undetermined ∧
      (article109.expected .established .undetermined .negated .negated .negated
          .undetermined .negated).secondTrigger = .negated ∧
      (article109.expected .negated .negated .established .undetermined .negated
          .established .established).fine = none ∧
      (article109.expected .negated .negated .established .undetermined .negated
          .established .established).secondFine = none ∧
      (article109.expected .negated .negated .established .undetermined .negated
          .established .established).firstTrigger = .undetermined ∧
      (article109.expected .negated .negated .established .undetermined .negated
          .negated .negated).firstTrigger = .negated ∧
      (article109.expected .established .negated .established .established .negated
          .negated .negated).fine = some ⟨50000000, 500000000, false⟩ ∧
      (article109.expected .negated .negated .established .established .established
          .negated .negated).fine = some ⟨50000000, 500000000, false⟩ ∧
      (article109.expected .negated .negated .negated .negated .established
          .undetermined .negated).firstTrigger = .undetermined ∧
      (article109.expected .negated .negated .negated .negated .established
          .negated .negated).firstTrigger = .negated ∧
      (article109.expected .negated .negated .negated .negated .established
          .negated .undetermined).secondTrigger = .undetermined ∧
      (article109.expected .negated .negated .negated .negated .established
          .negated .negated).secondTrigger = .negated := by
  decide
/-- 仅例外目的改建（化工与准入清单两路均否定）时，对任意逾期与
严重状态，两档均无区间、两触发均否定。 -/
theorem article109_exception_rebuild (overdue serious : FactStatus) :
    (article109.expected .negated .negated .established .established .negated
        overdue serious).fine = none ∧
      (article109.expected .negated .negated .established .established .negated
          overdue serious).secondFine = none ∧
      (article109.expected .negated .negated .established .established .negated
          overdue serious).firstTrigger = .negated ∧
      (article109.expected .negated .negated .established .established .negated
          overdue serious).secondTrigger = .negated := by
  cases overdue <;> cases serious <;> decide
theorem article109_fines_characterization
    (chemical tailingsNewExpand tailingsRebuild rebuildPurpose accessList overdue
      serious : FactStatus) (range secondRange : FineRange) :
    ((article109.expected chemical tailingsNewExpand tailingsRebuild rebuildPurpose
        accessList overdue serious).fine = some range ↔
      (chemical = .established ∨ tailingsNewExpand = .established ∨
          (tailingsRebuild = .established ∧ rebuildPurpose = .negated) ∨
          accessList = .established) ∧
        range = ⟨50000000, 500000000, false⟩) ∧
    ((article109.expected chemical tailingsNewExpand tailingsRebuild rebuildPurpose
        accessList overdue serious).secondFine = some secondRange ↔
      (chemical = .established ∨ tailingsNewExpand = .established ∨
          (tailingsRebuild = .established ∧ rebuildPurpose = .negated) ∨
          accessList = .established) ∧
        secondRange = ⟨5000000, 10000000, false⟩) := by
  have hconduct : ((chemical.or (tailingsNewExpand.or (tailingsRebuild.and rebuildPurpose.not))).or accessList) = .established ↔ (chemical = .established ∨ tailingsNewExpand = .established ∨ (tailingsRebuild = .established ∧ rebuildPurpose = .negated) ∨ accessList = .established) := by
    simp [factStatus_or_established_iff, factStatus_and_established_iff,
      factStatus_not_established_iff, or_assoc]
  have hfine : (article109.expected chemical tailingsNewExpand tailingsRebuild
        rebuildPurpose accessList overdue serious).fine = some range ↔
      ((chemical.or (tailingsNewExpand.or (tailingsRebuild.and rebuildPurpose.not))).or accessList) = .established ∧ range = ⟨50000000, 500000000, false⟩ := by
    cases h : ((chemical.or (tailingsNewExpand.or (tailingsRebuild.and rebuildPurpose.not))).or accessList) <;> simp [article109, h, eq_comm]
  have hsecond : (article109.expected chemical tailingsNewExpand tailingsRebuild
        rebuildPurpose accessList overdue serious).secondFine = some secondRange ↔
      ((chemical.or (tailingsNewExpand.or (tailingsRebuild.and rebuildPurpose.not))).or accessList) = .established ∧ secondRange = ⟨5000000, 10000000, false⟩ := by
    cases h : ((chemical.or (tailingsNewExpand.or (tailingsRebuild.and rebuildPurpose.not))).or accessList) <;> simp [article109, h, eq_comm]
  exact ⟨by rw [hfine, hconduct], by rw [hsecond, hconduct]⟩
theorem article109_triggers_iff
    (chemical tailingsNewExpand tailingsRebuild rebuildPurpose accessList overdue
      serious : FactStatus) :
    ((article109.expected chemical tailingsNewExpand tailingsRebuild rebuildPurpose
        accessList overdue serious).firstTrigger = .established ↔
      (chemical = .established ∨ tailingsNewExpand = .established ∨
          (tailingsRebuild = .established ∧ rebuildPurpose = .negated) ∨
          accessList = .established) ∧ overdue = .established) ∧
    ((article109.expected chemical tailingsNewExpand tailingsRebuild rebuildPurpose
        accessList overdue serious).secondTrigger = .established ↔
      (chemical = .established ∨ tailingsNewExpand = .established ∨
          (tailingsRebuild = .established ∧ rebuildPurpose = .negated) ∨
          accessList = .established) ∧ serious = .established) := by
  have hconduct : ((chemical.or (tailingsNewExpand.or (tailingsRebuild.and rebuildPurpose.not))).or accessList) = .established ↔ (chemical = .established ∨ tailingsNewExpand = .established ∨ (tailingsRebuild = .established ∧ rebuildPurpose = .negated) ∨ accessList = .established) := by
    simp [factStatus_or_established_iff, factStatus_and_established_iff,
      factStatus_not_established_iff, or_assoc]
  have hfirst : (article109.expected chemical tailingsNewExpand tailingsRebuild
        rebuildPurpose accessList overdue serious).firstTrigger = .established ↔
      ((chemical.or (tailingsNewExpand.or (tailingsRebuild.and rebuildPurpose.not))).or accessList) = .established ∧ overdue = .established := by
    show (((chemical.or (tailingsNewExpand.or (tailingsRebuild.and rebuildPurpose.not))).or accessList).and overdue) = .established ↔ _
    rw [factStatus_and_established_iff]
  have hsecond : (article109.expected chemical tailingsNewExpand tailingsRebuild
        rebuildPurpose accessList overdue serious).secondTrigger = .established ↔
      ((chemical.or (tailingsNewExpand.or (tailingsRebuild.and rebuildPurpose.not))).or accessList) = .established ∧ serious = .established := by
    show (((chemical.or (tailingsNewExpand.or (tailingsRebuild.and rebuildPurpose.not))).or accessList).and serious) = .established ↔ _
    rw [factStatus_and_established_iff]
  exact ⟨by rw [hfirst, hconduct], by rw [hsecond, hconduct]⟩
/-- 两触发的完整三态等式与否定充要：未定格不得改作否定。 -/
theorem article109_triggers_eq
    (chemical tailingsNewExpand tailingsRebuild rebuildPurpose accessList overdue
      serious : FactStatus) :
    ((article109.expected chemical tailingsNewExpand tailingsRebuild rebuildPurpose
        accessList overdue serious).firstTrigger =
      ((chemical.or (tailingsNewExpand.or
          (tailingsRebuild.and rebuildPurpose.not))).or accessList).and overdue ∧
     (article109.expected chemical tailingsNewExpand tailingsRebuild rebuildPurpose
        accessList overdue serious).secondTrigger =
      ((chemical.or (tailingsNewExpand.or
          (tailingsRebuild.and rebuildPurpose.not))).or accessList).and serious) ∧
    (((article109.expected chemical tailingsNewExpand tailingsRebuild rebuildPurpose
        accessList overdue serious).firstTrigger = .negated ↔
      (chemical = .negated ∧ tailingsNewExpand = .negated ∧
          (tailingsRebuild = .negated ∨ rebuildPurpose = .established) ∧
          accessList = .negated) ∨ overdue = .negated) ∧
     ((article109.expected chemical tailingsNewExpand tailingsRebuild rebuildPurpose
        accessList overdue serious).secondTrigger = .negated ↔
      (chemical = .negated ∧ tailingsNewExpand = .negated ∧
          (tailingsRebuild = .negated ∨ rebuildPurpose = .established) ∧
          accessList = .negated) ∨ serious = .negated)) := by
  have hneg : ((chemical.or (tailingsNewExpand.or (tailingsRebuild.and rebuildPurpose.not))).or accessList) = .negated ↔
      chemical = .negated ∧ tailingsNewExpand = .negated ∧
        (tailingsRebuild = .negated ∨ rebuildPurpose = .established) ∧
        accessList = .negated := by
    simp [factStatus_or_negated_iff, factStatus_and_negated_iff,
      factStatus_not_negated_iff, and_assoc]
  refine ⟨⟨rfl, rfl⟩, ?_, ?_⟩
  · show (((chemical.or (tailingsNewExpand.or (tailingsRebuild.and rebuildPurpose.not))).or accessList).and overdue) = .negated ↔ _
    rw [factStatus_and_negated_iff, hneg]
  · show (((chemical.or (tailingsNewExpand.or (tailingsRebuild.and rebuildPurpose.not))).or accessList).and serious) = .negated ↔ _
    rw [factStatus_and_negated_iff, hneg]
@[legal_model] def article110Paragraph1 :
    LegalModel (FactStatus → FactStatus → Nat → FineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_022", "2023-04-01"⟩ 110 "1"
        "违反本法规定，在黄河流域禁止开垦坡度以上陡坡地开垦种植农作物的，由县级以上地方人民政府水行政主管部门或者黄河流域管理机构及其所属管理机构责令停止违法行为，采取退耕、恢复植被等补救措施；按照开垦面积，可以对单位处每平方米一百元以下罚款、对个人处每平方米二十元以下罚款。"
     methods := [.literal]
     conclusion := "在黄河流域达到禁止开垦坡度（含恰达该坡度）以上陡坡地开垦种植农作物的，按照开垦面积，可以对单位处每平方米一百元以下罚款、对个人处每平方米二十元以下罚款；「可以按面积处」为裁量，零下限表示可以不处。"
     scopeNote := "只核第110条第1款按面积罚款区间；达到禁止开垦坡度含恰达，面积以百分之一平方米整数计，主体三态入参确立为单位、否定为个人、未定无区间，面积为零无区间，「可以按面积处」裁量档零下限表示可以不处，责令停止与补救措施不在本结论内。"
     externalFacts := ["是否在黄河流域达到禁止开垦坡度（含恰达）以上陡坡地开垦种植农作物",
       "主体是否为单位（确立为单位、否定为个人）",
       "开垦面积（百分之一平方米）"] },
   fun conduct unitSubject areaCentiSqm =>
     ⟨match conduct, unitSubject with
      | .established, .established =>
          if 0 < areaCentiSqm then some ⟨0, 100 * (areaCentiSqm : Int), true⟩ else none
      | .established, .negated =>
          if 0 < areaCentiSqm then some ⟨0, 20 * (areaCentiSqm : Int), true⟩ else none
      | _, _ => none, conduct⟩⟩
theorem article110Paragraph1_established :
    (article110Paragraph1.expected .established .established 150).fine =
        some ⟨0, 15000, true⟩ ∧
      (article110Paragraph1.expected .established .negated 150).fine =
        some ⟨0, 3000, true⟩ := by
  decide
theorem article110Paragraph1_gates :
    (article110Paragraph1.expected .negated .established 200).fine = none ∧
      (article110Paragraph1.expected .established .undetermined 200).fine = none ∧
      (article110Paragraph1.expected .established .established 0).fine = none ∧
      (article110Paragraph1.expected .undetermined .negated 200).trigger =
        .undetermined := by
  decide
theorem article110Paragraph1_fine_characterization (conduct unitSubject : FactStatus)
    (areaCentiSqm : Nat) (range : FineRange) :
    (article110Paragraph1.expected conduct unitSubject areaCentiSqm).fine = some range ↔
      conduct = .established ∧ 0 < areaCentiSqm ∧
        ((unitSubject = .established ∧ range = ⟨0, 100 * (areaCentiSqm : Int), true⟩) ∨
         (unitSubject = .negated ∧ range = ⟨0, 20 * (areaCentiSqm : Int), true⟩)) := by
  cases conduct <;> cases unitSubject <;>
    simp [article110Paragraph1, eq_comm] <;>
    split <;> simp_all
theorem article110Paragraph1_unit_ceiling_five_times_personal (areaCentiSqm : Nat) :
    (article110Paragraph1.expected .established .established areaCentiSqm).fine =
        (if 0 < areaCentiSqm then some ⟨0, 100 * (areaCentiSqm : Int), true⟩ else none) ∧
      (article110Paragraph1.expected .established .negated areaCentiSqm).fine =
        (if 0 < areaCentiSqm then some ⟨0, 20 * (areaCentiSqm : Int), true⟩ else none) ∧
      100 * (areaCentiSqm : Int) = 5 * (20 * (areaCentiSqm : Int)) := by
  refine ⟨rfl, rfl, by omega⟩

/-- 触发回传的完整三态等式与否定充要。 -/
theorem article110Paragraph1_trigger_eq (conduct unitSubject : FactStatus)
    (areaCentiSqm : Nat) :
    (article110Paragraph1.expected conduct unitSubject areaCentiSqm).trigger =
        conduct ∧
      ((article110Paragraph1.expected conduct unitSubject areaCentiSqm).trigger =
          .negated ↔ conduct = .negated) := by
  cases conduct <;> cases unitSubject <;> simp [article110Paragraph1]
/-- 「可以按面积处」为裁量档：零下限授权可以不处，字段为真锁定。 -/
theorem article110Paragraph1_zero_may_not_impose (areaCentiSqm : Nat)
    (h : 0 < areaCentiSqm) :
    (article110Paragraph1.expected .established .established areaCentiSqm).fine =
        some ⟨0, 100 * (areaCentiSqm : Int), true⟩ ∧
      (article110Paragraph1.expected .established .negated areaCentiSqm).fine =
        some ⟨0, 20 * (areaCentiSqm : Int), true⟩ ∧
      (⟨0, 100 * (areaCentiSqm : Int), true⟩ : FineRange).zeroMeansMayNotImpose =
        true := by
  simp [article110Paragraph1, h]

@[legal_model] def article110Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_022", "2023-04-01"⟩ 110 "2"
        "违反本法规定，在黄河流域损坏、擅自占用淤地坝的，由县级以上地方人民政府水行政主管部门或者黄河流域管理机构及其所属管理机构责令停止违法行为，限期治理或者采取补救措施，处十万元以上一百万元以下罚款；逾期不治理或者不采取补救措施的，代为治理或者采取补救措施，所需费用由违法者承担。"
     methods := [.literal]
     conclusion := "在黄河流域损坏、擅自占用淤地坝的，处十万元以上一百万元以下罚款；逾期不治理或者不采取补救措施的，触发代为治理或者采取补救措施。"
     scopeNote := "只核第110条第2款罚款区间与代为治理触发；损坏与擅自占用逐项独立入参，责令停止、限期治理与所需费用不在本结论内。"
     externalFacts := ["是否在黄河流域损坏淤地坝",
       "是否在黄河流域擅自占用淤地坝",
       "是否逾期不治理或者不采取补救措施"] },
   fun damage occupy overdue =>
     let conduct := damage.or occupy
     ⟨match conduct with
      | .established => some ⟨10000000, 100000000, false⟩
      | _ => none, conduct.and overdue⟩⟩
theorem article110Paragraph2_established :
    (article110Paragraph2.expected .established .negated .negated).fine =
        some ⟨10000000, 100000000, false⟩ ∧
      (article110Paragraph2.expected .negated .established .established).trigger =
        .established := by
  decide
theorem article110Paragraph2_gates :
    (article110Paragraph2.expected .negated .negated .established).fine = none ∧
      (article110Paragraph2.expected .established .undetermined .undetermined).fine =
        some ⟨10000000, 100000000, false⟩ ∧
      (article110Paragraph2.expected .established .undetermined .undetermined).trigger =
        .undetermined := by
  decide
theorem article110Paragraph2_fine_characterization (damage occupy overdue : FactStatus)
    (range : FineRange) :
    (article110Paragraph2.expected damage occupy overdue).fine = some range ↔
      (damage = .established ∨ occupy = .established) ∧
        range = ⟨10000000, 100000000, false⟩ := by
  cases damage <;> cases occupy <;> cases overdue <;>
    simp [article110Paragraph2, FactStatus.or, FactStatus.and, eq_comm]
theorem article110Paragraph2_trigger_iff (damage occupy overdue : FactStatus) :
    (article110Paragraph2.expected damage occupy overdue).trigger = .established ↔
      (damage = .established ∨ occupy = .established) ∧ overdue = .established := by
  cases damage <;> cases occupy <;> cases overdue <;>
    simp [article110Paragraph2, FactStatus.or, FactStatus.and]

/-- 代为治理触发的完整三态等式与否定充要，未定格不得改作否定。 -/
theorem article110Paragraph2_trigger_eq (damage occupy overdue : FactStatus) :
    (article110Paragraph2.expected damage occupy overdue).trigger =
        (damage.or occupy).and overdue ∧
      ((article110Paragraph2.expected damage occupy overdue).trigger = .negated ↔
        (damage = .negated ∧ occupy = .negated) ∨ overdue = .negated) ∧
      (article110Paragraph2.expected .negated .established .undetermined).trigger =
        .undetermined ∧
      (article110Paragraph2.expected .negated .established .negated).trigger =
        .negated := by
  cases damage <;> cases occupy <;> cases overdue <;>
    simp [article110Paragraph2, FactStatus.or, FactStatus.and]

@[legal_model] def article110Paragraph3 :
    LegalModel (FactStatus → FactStatus → FactStatus → TwoFineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_022", "2023-04-01"⟩ 110 "3"
        "违反本法规定，在黄河流域从事生产建设活动造成水土流失未进行治理，或者治理不符合国家规定的相关标准的，由县级以上地方人民政府水行政主管部门或者黄河流域管理机构及其所属管理机构责令限期治理，对单位处二万元以上二十万元以下罚款，对个人可以处二万元以下罚款；逾期不治理的，代为治理，所需费用由违法者承担。"
     methods := [.literal]
     conclusion := "在黄河流域从事生产建设活动造成水土流失未进行治理，或者治理不符合国家规定的相关标准的，对单位处二万元以上二十万元以下罚款，对个人可以处二万元以下罚款；逾期不治理的，触发代为治理。"
     scopeNote := "只核第110条第3款单位与个人两项罚款区间与代为治理触发；未治理与治理不符合标准逐项独立入参，个人档为「可以处」裁量档故零下限表示可以不处，单位档为必罚档，责令限期治理与所需费用不在本结论内。"
     externalFacts := ["是否在黄河流域从事生产建设活动造成水土流失未进行治理",
       "是否治理不符合国家规定的相关标准",
       "是否逾期不治理"] },
   fun untreated substandard overdue =>
     let conduct := untreated.or substandard
     ⟨match conduct with
      | .established => some ⟨2000000, 20000000, false⟩
      | _ => none,
      match conduct with
      | .established => some ⟨0, 2000000, true⟩
      | _ => none, conduct.and overdue⟩⟩
theorem article110Paragraph3_established :
    (article110Paragraph3.expected .established .negated .negated).fine =
        some ⟨2000000, 20000000, false⟩ ∧
      (article110Paragraph3.expected .negated .established .established).secondFine =
        some ⟨0, 2000000, true⟩ ∧
      (article110Paragraph3.expected .negated .established .established).trigger =
        .established := by
  decide
theorem article110Paragraph3_gates :
    (article110Paragraph3.expected .negated .negated .established).fine = none ∧
      (article110Paragraph3.expected .negated .negated .established).secondFine = none ∧
      (article110Paragraph3.expected .established .undetermined .undetermined).fine =
        some ⟨2000000, 20000000, false⟩ ∧
      (article110Paragraph3.expected .established .undetermined .undetermined).trigger =
        .undetermined := by
  decide
theorem article110Paragraph3_fines_characterization (untreated substandard overdue : FactStatus)
    (range secondRange : FineRange) :
    ((article110Paragraph3.expected untreated substandard overdue).fine = some range ↔
      (untreated = .established ∨ substandard = .established) ∧
        range = ⟨2000000, 20000000, false⟩) ∧
    ((article110Paragraph3.expected untreated substandard overdue).secondFine =
        some secondRange ↔
      (untreated = .established ∨ substandard = .established) ∧
        secondRange = ⟨0, 2000000, true⟩) := by
  cases untreated <;> cases substandard <;> cases overdue <;>
    simp [article110Paragraph3, FactStatus.or, FactStatus.and, eq_comm]
theorem article110Paragraph3_trigger_iff (untreated substandard overdue : FactStatus) :
    (article110Paragraph3.expected untreated substandard overdue).trigger = .established ↔
      (untreated = .established ∨ substandard = .established) ∧
        overdue = .established := by
  cases untreated <;> cases substandard <;> cases overdue <;>
    simp [article110Paragraph3, FactStatus.or, FactStatus.and]

/-- 代为治理触发的完整三态等式与否定充要，未定格不得改作否定。 -/
theorem article110Paragraph3_trigger_eq (untreated substandard overdue : FactStatus) :
    (article110Paragraph3.expected untreated substandard overdue).trigger =
        (untreated.or substandard).and overdue ∧
      ((article110Paragraph3.expected untreated substandard overdue).trigger =
          .negated ↔
        (untreated = .negated ∧ substandard = .negated) ∨ overdue = .negated) ∧
      (article110Paragraph3.expected .negated .established .undetermined).trigger =
        .undetermined ∧
      (article110Paragraph3.expected .negated .established .negated).trigger =
        .negated := by
  cases untreated <;> cases substandard <;> cases overdue <;>
    simp [article110Paragraph3, FactStatus.or, FactStatus.and]
/-- 个人档「可以处」为裁量档：零下限授权可以不处，字段为真锁定；
单位档为必罚档不在此列。 -/
theorem article110Paragraph3_personal_zero_may_not_impose
    (untreated substandard overdue : FactStatus)
    (h : untreated = .established ∨ substandard = .established) :
    (article110Paragraph3.expected untreated substandard overdue).secondFine =
        some ⟨0, 2000000, true⟩ ∧
      (⟨0, 2000000, true⟩ : FineRange).zeroMeansMayNotImpose = true := by
  cases untreated <;> cases substandard <;> cases overdue <;>
    simp [article110Paragraph3, FactStatus.or, FactStatus.and] at h ⊢

@[legal_model] def article112Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_022", "2023-04-01"⟩ 112 "1"
        "违反本法规定，禁渔期内在黄河流域重点水域从事天然渔业资源生产性捕捞的，由县级以上地方人民政府农业农村主管部门没收渔获物、违法所得以及用于违法活动的渔船、渔具和其他工具，并处一万元以上五万元以下罚款；采用电鱼、毒鱼、炸鱼等方式捕捞，或者有其他严重情节的，并处五万元以上五十万元以下罚款。"
     methods := [.literal]
     conclusion := "禁渔期内在黄河流域重点水域从事天然渔业资源生产性捕捞的，并处一万元以上五万元以下罚款；采用电鱼、毒鱼、炸鱼等方式捕捞，或者有其他严重情节的，并处五万元以上五十万元以下罚款，并触发没收。"
     scopeNote := "只核第112条第1款罚款区间与没收触发；电鱼、毒鱼、炸鱼与其他严重情节逐项独立入参，没收对象范围不在本结论内。"
     externalFacts := ["是否禁渔期内在黄河流域重点水域从事天然渔业资源生产性捕捞",
       "是否采用电鱼方式捕捞",
       "是否采用毒鱼方式捕捞",
       "是否采用炸鱼方式捕捞",
       "是否有其他严重情节"] },
   fun conduct electric poison blast otherSerious =>
     let serious := ((electric.or poison).or blast).or otherSerious
     ⟨match conduct, serious with
      | .established, .negated => some ⟨1000000, 5000000, false⟩
      | .established, .established => some ⟨5000000, 50000000, false⟩
      | _, _ => none, conduct⟩⟩
theorem article112Paragraph1_established :
    (article112Paragraph1.expected .established .negated .negated .negated .negated).fine =
        some ⟨1000000, 5000000, false⟩ ∧
      (article112Paragraph1.expected .established .negated .established .negated .negated).fine =
        some ⟨5000000, 50000000, false⟩ ∧
      (article112Paragraph1.expected .established .negated .negated .negated .established).fine =
        some ⟨5000000, 50000000, false⟩ := by
  decide
theorem article112Paragraph1_gates :
    (article112Paragraph1.expected .negated .established .negated .negated .negated).fine =
        none ∧
      (article112Paragraph1.expected .established .undetermined .negated .negated .negated).fine =
        none ∧
      (article112Paragraph1.expected .established .undetermined .negated .negated .negated).trigger =
        .established ∧
      (article112Paragraph1.expected .undetermined .established .negated .negated .negated).trigger =
        .undetermined := by
  decide
theorem article112Paragraph1_fine_characterization
    (conduct electric poison blast otherSerious : FactStatus) (range : FineRange) :
    (article112Paragraph1.expected conduct electric poison blast otherSerious).fine =
        some range ↔
      (conduct = .established ∧ electric = .negated ∧ poison = .negated ∧
          blast = .negated ∧ otherSerious = .negated ∧ range = ⟨1000000, 5000000, false⟩) ∨
      (conduct = .established ∧
          (electric = .established ∨ poison = .established ∨ blast = .established ∨
            otherSerious = .established) ∧ range = ⟨5000000, 50000000, false⟩) := by
  cases conduct <;> cases electric <;> cases poison <;> cases blast <;>
    cases otherSerious <;>
    simp [article112Paragraph1, FactStatus.or, eq_comm]
theorem article112Paragraph1_trigger_iff
    (conduct electric poison blast otherSerious : FactStatus) :
    (article112Paragraph1.expected conduct electric poison blast otherSerious).trigger =
        .established ↔ conduct = .established := by
  cases conduct <;> cases electric <;> cases poison <;> cases blast <;>
    cases otherSerious <;> simp [article112Paragraph1, FactStatus.or]

/-- 没收触发的完整三态等式与否定充要，未定格不得改作否定。 -/
theorem article112Paragraph1_trigger_eq
    (conduct electric poison blast otherSerious : FactStatus) :
    (article112Paragraph1.expected conduct electric poison blast otherSerious).trigger =
        conduct ∧
      ((article112Paragraph1.expected conduct electric poison blast
          otherSerious).trigger = .negated ↔ conduct = .negated) ∧
      (article112Paragraph1.expected .undetermined .negated .negated .negated
          .negated).trigger = .undetermined ∧
      (article112Paragraph1.expected .negated .negated .negated .negated
          .negated).trigger = .negated := by
  cases conduct <;> cases electric <;> cases poison <;> cases blast <;>
    cases otherSerious <;> simp [article112Paragraph1, FactStatus.or]

@[legal_model] def article112Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_022", "2023-04-01"⟩ 112 "2"
        "违反本法规定，在黄河流域开放水域养殖、投放外来物种或者其他非本地物种种质资源的，由县级以上地方人民政府农业农村主管部门责令限期捕回，处十万元以下罚款；造成严重后果的，处十万元以上一百万元以下罚款；逾期不捕回的，代为捕回或者采取降低负面影响的措施，所需费用由违法者承担。"
     methods := [.literal]
     conclusion := "在黄河流域开放水域养殖、投放外来物种或者其他非本地物种种质资源的，处十万元以下罚款（条文未明定下限，零仅为数值包络，不表示可以不罚）；造成严重后果的，处十万元以上一百万元以下罚款；逾期不捕回的，触发代为捕回或者采取降低负面影响的措施。"
     scopeNote := "只核第112条第2款罚款区间与代为捕回触发；养殖与投放逐项独立入参，普通档为必罚档、条文未明定下限，零只是数值包络，不表示可以不罚或者零元可罚，亦不推定法定最低额，责令限期捕回与所需费用不在本结论内。"
     externalFacts := ["是否在黄河流域开放水域养殖外来物种或者其他非本地物种种质资源",
       "是否在黄河流域开放水域投放外来物种或者其他非本地物种种质资源",
       "是否造成严重后果",
       "是否逾期不捕回"] },
   fun breed release serious overdue =>
     let conduct := breed.or release
     ⟨match conduct, serious with
      | .established, .negated => some ⟨0, 10000000, false⟩
      | .established, .established => some ⟨10000000, 100000000, false⟩
      | _, _ => none, conduct.and overdue⟩⟩
theorem article112Paragraph2_established :
    (article112Paragraph2.expected .established .negated .negated .negated).fine =
        some ⟨0, 10000000, false⟩ ∧
      (article112Paragraph2.expected .negated .established .established .established).fine =
        some ⟨10000000, 100000000, false⟩ ∧
      (article112Paragraph2.expected .negated .established .established .established).trigger =
        .established := by
  decide
theorem article112Paragraph2_gates :
    (article112Paragraph2.expected .negated .negated .established .established).fine = none ∧
      (article112Paragraph2.expected .established .negated .undetermined .negated).fine = none ∧
      (article112Paragraph2.expected .established .negated .negated .undetermined).fine =
        some ⟨0, 10000000, false⟩ ∧
      (article112Paragraph2.expected .established .negated .negated .undetermined).trigger =
        .undetermined := by
  decide
theorem article112Paragraph2_fine_characterization (breed release serious overdue : FactStatus)
    (range : FineRange) :
    (article112Paragraph2.expected breed release serious overdue).fine = some range ↔
      ((breed = .established ∨ release = .established) ∧ serious = .negated ∧
        range = ⟨0, 10000000, false⟩) ∨
      ((breed = .established ∨ release = .established) ∧ serious = .established ∧
        range = ⟨10000000, 100000000, false⟩) := by
  cases breed <;> cases release <;> cases serious <;> cases overdue <;>
    simp [article112Paragraph2, FactStatus.or, FactStatus.and, eq_comm]
theorem article112Paragraph2_trigger_iff (breed release serious overdue : FactStatus) :
    (article112Paragraph2.expected breed release serious overdue).trigger = .established ↔
      (breed = .established ∨ release = .established) ∧ overdue = .established := by
  cases breed <;> cases release <;> cases serious <;> cases overdue <;>
    simp [article112Paragraph2, FactStatus.or, FactStatus.and]

/-- 代为捕回触发的完整三态等式与否定充要，未定格不得改作否定。 -/
theorem article112Paragraph2_trigger_eq (breed release serious overdue : FactStatus) :
    (article112Paragraph2.expected breed release serious overdue).trigger =
        (breed.or release).and overdue ∧
      ((article112Paragraph2.expected breed release serious overdue).trigger =
          .negated ↔
        (breed = .negated ∧ release = .negated) ∨ overdue = .negated) ∧
      (article112Paragraph2.expected .negated .established .negated
          .undetermined).trigger = .undetermined ∧
      (article112Paragraph2.expected .negated .established .negated
          .negated).trigger = .negated := by
  cases breed <;> cases release <;> cases serious <;> cases overdue <;>
    simp [article112Paragraph2, FactStatus.or, FactStatus.and]
/-- 普通档「处十万元以下」为必罚档：零只是未明定下限的数值包络，
不授权不罚或者零元可罚，字段为假且结果恒为该区间而非无区间锁定。 -/
theorem article112Paragraph2_zero_not_authorized
    (breed release overdue : FactStatus)
    (h : breed = .established ∨ release = .established) :
    (article112Paragraph2.expected breed release .negated overdue).fine =
        some ⟨0, 10000000, false⟩ ∧
      (⟨0, 10000000, false⟩ : FineRange).zeroMeansMayNotImpose = false := by
  cases breed <;> cases release <;> cases overdue <;>
    simp [article112Paragraph2, FactStatus.or, FactStatus.and] at h ⊢

@[legal_model] def article112Paragraph3 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_022", "2023-04-01"⟩ 112 "3"
        "违反本法规定，在三门峡、小浪底、故县、陆浑、河口村水库库区采用网箱、围网或者拦河拉网方式养殖，妨碍水沙调控和防洪的，由县级以上地方人民政府农业农村主管部门责令停止违法行为，拆除网箱、围网或者拦河拉网，处十万元以下罚款；造成严重后果的，处十万元以上一百万元以下罚款。"
     methods := [.literal]
     conclusion := "在三门峡、小浪底、故县、陆浑、河口村水库库区采用网箱、围网或者拦河拉网方式养殖，妨碍水沙调控和防洪的，处十万元以下罚款（条文未明定下限，零仅为数值包络，不表示可以不罚）并触发拆除；造成严重后果的，处十万元以上一百万元以下罚款。"
     scopeNote := "只核第112条第3款罚款区间与拆除触发；网箱、围网、拦河拉网逐项独立入参且须妨碍水沙调控和防洪，普通档为必罚档、条文未明定下限，零只是数值包络，不表示可以不罚或者零元可罚，亦不推定法定最低额，责令停止不在本结论内。"
     externalFacts := ["是否在三门峡、小浪底、故县、陆浑、河口村水库库区采用网箱方式养殖",
       "是否在三门峡、小浪底、故县、陆浑、河口村水库库区采用围网方式养殖",
       "是否在三门峡、小浪底、故县、陆浑、河口村水库库区采用拦河拉网方式养殖",
       "是否妨碍水沙调控和防洪",
       "是否造成严重后果"] },
   fun cage fence net hindrance serious =>
     let conduct := ((cage.or fence).or net).and hindrance
     ⟨match conduct, serious with
      | .established, .negated => some ⟨0, 10000000, false⟩
      | .established, .established => some ⟨10000000, 100000000, false⟩
      | _, _ => none, conduct⟩⟩
theorem article112Paragraph3_established :
    (article112Paragraph3.expected .established .negated .negated .established .negated).fine =
        some ⟨0, 10000000, false⟩ ∧
      (article112Paragraph3.expected .negated .negated .established .established .established).fine =
        some ⟨10000000, 100000000, false⟩ ∧
      (article112Paragraph3.expected .negated .negated .established .established .established).trigger =
        .established := by
  decide
theorem article112Paragraph3_gates :
    (article112Paragraph3.expected .established .negated .negated .negated .established).fine =
        none ∧
      (article112Paragraph3.expected .established .undetermined .negated .established .undetermined).fine =
        none ∧
      (article112Paragraph3.expected .established .undetermined .negated .established .undetermined).trigger =
        .established := by
  decide
theorem article112Paragraph3_fine_characterization
    (cage fence net hindrance serious : FactStatus) (range : FineRange) :
    (article112Paragraph3.expected cage fence net hindrance serious).fine = some range ↔
      (((cage = .established ∨ fence = .established ∨ net = .established) ∧
          hindrance = .established) ∧ serious = .negated ∧ range = ⟨0, 10000000, false⟩) ∨
      (((cage = .established ∨ fence = .established ∨ net = .established) ∧
          hindrance = .established) ∧ serious = .established ∧
        range = ⟨10000000, 100000000, false⟩) := by
  cases cage <;> cases fence <;> cases net <;> cases hindrance <;> cases serious <;>
    simp [article112Paragraph3, FactStatus.or, FactStatus.and, eq_comm]
theorem article112Paragraph3_trigger_iff
    (cage fence net hindrance serious : FactStatus) :
    (article112Paragraph3.expected cage fence net hindrance serious).trigger =
        .established ↔
      (cage = .established ∨ fence = .established ∨ net = .established) ∧
        hindrance = .established := by
  cases cage <;> cases fence <;> cases net <;> cases hindrance <;> cases serious <;>
    simp [article112Paragraph3, FactStatus.or, FactStatus.and]

/-- 拆除触发的完整三态等式与否定充要，未定格不得改作否定。 -/
theorem article112Paragraph3_trigger_eq
    (cage fence net hindrance serious : FactStatus) :
    (article112Paragraph3.expected cage fence net hindrance serious).trigger =
        ((cage.or fence).or net).and hindrance ∧
      ((article112Paragraph3.expected cage fence net hindrance serious).trigger =
          .negated ↔
        (cage = .negated ∧ fence = .negated ∧ net = .negated) ∨
          hindrance = .negated) ∧
      (article112Paragraph3.expected .negated .established .negated .undetermined
          .negated).trigger = .undetermined ∧
      (article112Paragraph3.expected .negated .established .negated .negated
          .negated).trigger = .negated := by
  cases cage <;> cases fence <;> cases net <;> cases hindrance <;>
    cases serious <;> simp [article112Paragraph3, FactStatus.or, FactStatus.and]
/-- 普通档「处十万元以下」为必罚档：零只是未明定下限的数值包络，
不授权不罚或者零元可罚，字段为假且结果恒为该区间而非无区间锁定。 -/
theorem article112Paragraph3_zero_not_authorized
    (cage fence net : FactStatus)
    (h : cage = .established ∨ fence = .established ∨ net = .established) :
    (article112Paragraph3.expected cage fence net .established .negated).fine =
        some ⟨0, 10000000, false⟩ ∧
      (⟨0, 10000000, false⟩ : FineRange).zeroMeansMayNotImpose = false := by
  cases cage <;> cases fence <;> cases net <;>
    simp [article112Paragraph3, FactStatus.or, FactStatus.and] at h ⊢

@[legal_model] def article113 :
    LegalModel (FactStatus → FactStatus → FactStatus → FineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_022", "2023-04-01"⟩ 113 "1"
        "违反本法规定，未经批准擅自取水，或者未依照批准的取水许可规定条件取水的，由县级以上地方人民政府水行政主管部门或者黄河流域管理机构及其所属管理机构责令停止违法行为，限期采取补救措施，处五万元以上五十万元以下罚款；情节严重的，吊销取水许可证。"
     methods := [.literal]
     conclusion := "未经批准擅自取水，或者未依照批准的取水许可规定条件取水的，处五万元以上五十万元以下罚款；情节严重的，触发吊销取水许可证。"
     scopeNote := "只核第113条罚款区间与吊销取水许可证触发；两类取水行为逐项独立入参，责令停止与限期补救不在本结论内。"
     externalFacts := ["是否未经批准擅自取水",
       "是否未依照批准的取水许可规定条件取水",
       "是否情节严重"] },
   fun unauthorized noncompliant serious =>
     let conduct := unauthorized.or noncompliant
     ⟨match conduct with
      | .established => some ⟨5000000, 50000000, false⟩
      | _ => none, conduct.and serious⟩⟩
theorem article113_established :
    (article113.expected .established .negated .negated).fine = some ⟨5000000, 50000000, false⟩ ∧
      (article113.expected .negated .established .established).trigger = .established := by
  decide
theorem article113_gates :
    (article113.expected .negated .negated .established).fine = none ∧
      (article113.expected .established .undetermined .undetermined).fine =
        some ⟨5000000, 50000000, false⟩ ∧
      (article113.expected .established .undetermined .undetermined).trigger =
        .undetermined := by
  decide
theorem article113_fine_characterization (unauthorized noncompliant serious : FactStatus)
    (range : FineRange) :
    (article113.expected unauthorized noncompliant serious).fine = some range ↔
      (unauthorized = .established ∨ noncompliant = .established) ∧
        range = ⟨5000000, 50000000, false⟩ := by
  cases unauthorized <;> cases noncompliant <;> cases serious <;>
    simp [article113, FactStatus.or, FactStatus.and, eq_comm]
theorem article113_trigger_iff (unauthorized noncompliant serious : FactStatus) :
    (article113.expected unauthorized noncompliant serious).trigger = .established ↔
      (unauthorized = .established ∨ noncompliant = .established) ∧
        serious = .established := by
  cases unauthorized <;> cases noncompliant <;> cases serious <;>
    simp [article113, FactStatus.or, FactStatus.and]

/-- 吊销触发的完整三态等式与否定充要，未定格不得改作否定。 -/
theorem article113_trigger_eq (unauthorized noncompliant serious : FactStatus) :
    (article113.expected unauthorized noncompliant serious).trigger =
        (unauthorized.or noncompliant).and serious ∧
      ((article113.expected unauthorized noncompliant serious).trigger =
          .negated ↔
        (unauthorized = .negated ∧ noncompliant = .negated) ∨
          serious = .negated) ∧
      (article113.expected .negated .established .undetermined).trigger =
        .undetermined ∧
      (article113.expected .negated .established .negated).trigger = .negated := by
  cases unauthorized <;> cases noncompliant <;> cases serious <;>
    simp [article113, FactStatus.or, FactStatus.and]

@[legal_model] def article114 :
    LegalModel (FactStatus → FactStatus → FactStatus → FineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_022", "2023-04-01"⟩ 114 "1"
        "违反本法规定，黄河流域以及黄河流经省、自治区其他黄河供水区相关县级行政区域的用水单位用水超过强制性用水定额，未按照规定期限实施节水技术改造的，由县级以上地方人民政府水行政主管部门或者黄河流域管理机构及其所属管理机构责令限期整改，可以处十万元以下罚款；情节严重的，处十万元以上五十万元以下罚款，吊销取水许可证。"
     methods := [.literal]
     conclusion := "黄河流域以及黄河流经省、自治区其他黄河供水区相关县级行政区域的用水单位用水超过强制性用水定额，未按照规定期限实施节水技术改造的，可以处十万元以下罚款；情节严重的，处十万元以上五十万元以下罚款，并触发吊销取水许可证。"
     scopeNote := "只核第114条罚款区间与吊销取水许可证触发；超定额与未按期改造须同时成立，普通档为「可以处」裁量档、零下限表示可以不处，严重档为必罚档，责令限期整改不在本结论内。"
     externalFacts := ["用水单位是否用水超过强制性用水定额",
       "是否未按照规定期限实施节水技术改造",
       "是否情节严重"] },
   fun exceed overdueRetrofit serious =>
     let conduct := exceed.and overdueRetrofit
     ⟨match conduct, serious with
      | .established, .negated => some ⟨0, 10000000, true⟩
      | .established, .established => some ⟨10000000, 50000000, false⟩
      | _, _ => none, conduct.and serious⟩⟩
theorem article114_established :
    (article114.expected .established .established .negated).fine = some ⟨0, 10000000, true⟩ ∧
      (article114.expected .established .established .established).fine =
        some ⟨10000000, 50000000, false⟩ ∧
      (article114.expected .established .established .established).trigger =
        .established := by
  decide
theorem article114_gates :
    (article114.expected .established .negated .established).fine = none ∧
      (article114.expected .negated .established .established).fine = none ∧
      (article114.expected .established .established .undetermined).fine = none ∧
      (article114.expected .established .undetermined .established).trigger =
        .undetermined := by
  decide
theorem article114_fine_characterization (exceed overdueRetrofit serious : FactStatus)
    (range : FineRange) :
    (article114.expected exceed overdueRetrofit serious).fine = some range ↔
      (exceed = .established ∧ overdueRetrofit = .established ∧ serious = .negated ∧
        range = ⟨0, 10000000, true⟩) ∨
      (exceed = .established ∧ overdueRetrofit = .established ∧ serious = .established ∧
        range = ⟨10000000, 50000000, false⟩) := by
  cases exceed <;> cases overdueRetrofit <;> cases serious <;>
    simp [article114, FactStatus.and, eq_comm]
theorem article114_trigger_iff (exceed overdueRetrofit serious : FactStatus) :
    (article114.expected exceed overdueRetrofit serious).trigger = .established ↔
      exceed = .established ∧ overdueRetrofit = .established ∧ serious = .established := by
  cases exceed <;> cases overdueRetrofit <;> cases serious <;>
    simp [article114, FactStatus.and]

/-- 吊销触发的完整三态等式与否定充要，未定格不得改作否定。 -/
theorem article114_trigger_eq (exceed overdueRetrofit serious : FactStatus) :
    (article114.expected exceed overdueRetrofit serious).trigger =
        (exceed.and overdueRetrofit).and serious ∧
      ((article114.expected exceed overdueRetrofit serious).trigger = .negated ↔
        exceed = .negated ∨ overdueRetrofit = .negated ∨ serious = .negated) ∧
      (article114.expected .established .established .undetermined).trigger =
        .undetermined ∧
      (article114.expected .established .established .negated).trigger =
        .negated := by
  cases exceed <;> cases overdueRetrofit <;> cases serious <;>
    simp [article114, FactStatus.and]
/-- 普通档「可以处十万元以下」为裁量档：零下限授权可以不处，
字段为真锁定，与必罚上限档相区分。 -/
theorem article114_zero_may_not_impose :
    (article114.expected .established .established .negated).fine =
        some ⟨0, 10000000, true⟩ ∧
      (⟨0, 10000000, true⟩ : FineRange).zeroMeansMayNotImpose = true := by
  decide

@[legal_model] def article115Paragraph1 :
    LegalModel (FactStatus → FactStatus → FineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_022", "2023-04-01"⟩ 115 "1"
        "违反本法规定，黄河流域以及黄河流经省、自治区其他黄河供水区相关县级行政区域取水量达到取水规模以上的单位未安装在线计量设施的，由县级以上地方人民政府水行政主管部门或者黄河流域管理机构及其所属管理机构责令限期安装，并按照日最大取水能力计算的取水量计征相关费用，处二万元以上十万元以下罚款；情节严重的，处十万元以上五十万元以下罚款，吊销取水许可证。"
     methods := [.literal]
     conclusion := "黄河流域以及黄河流经省、自治区其他黄河供水区相关县级行政区域取水量达到取水规模以上的单位未安装在线计量设施的，处二万元以上十万元以下罚款；情节严重的，处十万元以上五十万元以下罚款，并触发吊销取水许可证。"
     scopeNote := "只核第115条第1款罚款区间与吊销取水许可证触发；责令限期安装与按照日最大取水能力计征相关费用不在本结论内。"
     externalFacts := ["取水量达到取水规模以上的单位是否未安装在线计量设施",
       "是否情节严重"] },
   fun conduct serious =>
     ⟨match conduct, serious with
      | .established, .negated => some ⟨2000000, 10000000, false⟩
      | .established, .established => some ⟨10000000, 50000000, false⟩
      | _, _ => none, conduct.and serious⟩⟩
theorem article115Paragraph1_established :
    (article115Paragraph1.expected .established .negated).fine = some ⟨2000000, 10000000, false⟩ ∧
      (article115Paragraph1.expected .established .established).fine =
        some ⟨10000000, 50000000, false⟩ ∧
      (article115Paragraph1.expected .established .established).trigger = .established := by
  decide
theorem article115Paragraph1_gates :
    (article115Paragraph1.expected .negated .established).fine = none ∧
      (article115Paragraph1.expected .established .undetermined).fine = none ∧
      (article115Paragraph1.expected .undetermined .established).trigger = .undetermined := by
  decide
theorem article115Paragraph1_fine_characterization (conduct serious : FactStatus)
    (range : FineRange) :
    (article115Paragraph1.expected conduct serious).fine = some range ↔
      (conduct = .established ∧ serious = .negated ∧ range = ⟨2000000, 10000000, false⟩) ∨
      (conduct = .established ∧ serious = .established ∧ range = ⟨10000000, 50000000, false⟩) := by
  cases conduct <;> cases serious <;>
    simp [article115Paragraph1, FactStatus.and, eq_comm]
theorem article115Paragraph1_trigger_iff (conduct serious : FactStatus) :
    (article115Paragraph1.expected conduct serious).trigger = .established ↔
      conduct = .established ∧ serious = .established := by
  cases conduct <;> cases serious <;> simp [article115Paragraph1, FactStatus.and]

/-- 吊销触发的完整三态等式与否定充要，未定格不得改作否定。 -/
theorem article115Paragraph1_trigger_eq (conduct serious : FactStatus) :
    (article115Paragraph1.expected conduct serious).trigger =
        conduct.and serious ∧
      ((article115Paragraph1.expected conduct serious).trigger = .negated ↔
        conduct = .negated ∨ serious = .negated) ∧
      (article115Paragraph1.expected .established .undetermined).trigger =
        .undetermined ∧
      (article115Paragraph1.expected .established .negated).trigger = .negated := by
  cases conduct <;> cases serious <;>
    simp [article115Paragraph1, FactStatus.and]

@[legal_model] def article115Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_022", "2023-04-01"⟩ 115 "2"
        "违反本法规定，在线计量设施不合格或者运行不正常的，由县级以上地方人民政府水行政主管部门或者黄河流域管理机构及其所属管理机构责令限期更换或者修复；逾期不更换或者不修复的，按照日最大取水能力计算的取水量计征相关费用，处五万元以下罚款；情节严重的，吊销取水许可证。"
     methods := [.literal]
     conclusion := "在线计量设施不合格或者运行不正常，逾期不更换或者不修复的，处五万元以下罚款（条文未明定下限，零仅为数值包络，不表示可以不罚）；情节严重的，触发吊销取水许可证。"
     scopeNote := "只核第115条第2款逾期罚款区间与吊销取水许可证触发；不合格与运行不正常逐项独立入参，逾期档为必罚档、条文未明定下限，零只是数值包络，不表示可以不罚或者零元可罚，亦不推定法定最低额，吊销按逾期语境门控，责令限期更换修复与计征相关费用不在本结论内。"
     externalFacts := ["在线计量设施是否不合格",
       "在线计量设施是否运行不正常",
       "是否逾期不更换或者不修复",
       "是否情节严重"] },
   fun defective abnormal overdue serious =>
     let conduct := defective.or abnormal
     ⟨match conduct, overdue with
      | .established, .established => some ⟨0, 5000000, false⟩
      | _, _ => none, (conduct.and overdue).and serious⟩⟩
theorem article115Paragraph2_established :
    (article115Paragraph2.expected .established .negated .established .negated).fine =
        some ⟨0, 5000000, false⟩ ∧
      (article115Paragraph2.expected .negated .established .established .established).trigger =
        .established := by
  decide
theorem article115Paragraph2_gates :
    (article115Paragraph2.expected .established .negated .negated .established).fine = none ∧
      (article115Paragraph2.expected .established .negated .negated .established).trigger =
        .negated ∧
      (article115Paragraph2.expected .established .undetermined .undetermined .established).fine =
        none ∧
      (article115Paragraph2.expected .negated .negated .established .established).fine = none := by
  decide
theorem article115Paragraph2_fine_characterization
    (defective abnormal overdue serious : FactStatus) (range : FineRange) :
    (article115Paragraph2.expected defective abnormal overdue serious).fine = some range ↔
      (defective = .established ∨ abnormal = .established) ∧ overdue = .established ∧
        range = ⟨0, 5000000, false⟩ := by
  cases defective <;> cases abnormal <;> cases overdue <;> cases serious <;>
    simp [article115Paragraph2, FactStatus.or, FactStatus.and, eq_comm]
theorem article115Paragraph2_trigger_iff
    (defective abnormal overdue serious : FactStatus) :
    (article115Paragraph2.expected defective abnormal overdue serious).trigger =
        .established ↔
      (defective = .established ∨ abnormal = .established) ∧ overdue = .established ∧
        serious = .established := by
  cases defective <;> cases abnormal <;> cases overdue <;> cases serious <;>
    simp [article115Paragraph2, FactStatus.or, FactStatus.and]

/-- 吊销触发的完整三态等式与否定充要，未定格不得改作否定。 -/
theorem article115Paragraph2_trigger_eq
    (defective abnormal overdue serious : FactStatus) :
    (article115Paragraph2.expected defective abnormal overdue serious).trigger =
        ((defective.or abnormal).and overdue).and serious ∧
      ((article115Paragraph2.expected defective abnormal overdue serious).trigger =
          .negated ↔
        (defective = .negated ∧ abnormal = .negated) ∨ overdue = .negated ∨
          serious = .negated) ∧
      (article115Paragraph2.expected .negated .established .established
          .undetermined).trigger = .undetermined ∧
      (article115Paragraph2.expected .negated .established .established
          .negated).trigger = .negated := by
  cases defective <;> cases abnormal <;> cases overdue <;> cases serious <;>
    simp [article115Paragraph2, FactStatus.or, FactStatus.and]
/-- 逾期档「处五万元以下」为必罚档：零只是未明定下限的数值包络，
不授权不罚或者零元可罚，字段为假且结果恒为该区间而非无区间锁定。 -/
theorem article115Paragraph2_zero_not_authorized
    (defective abnormal serious : FactStatus)
    (h : defective = .established ∨ abnormal = .established) :
    (article115Paragraph2.expected defective abnormal .established serious).fine =
        some ⟨0, 5000000, false⟩ ∧
      (⟨0, 5000000, false⟩ : FineRange).zeroMeansMayNotImpose = false := by
  cases defective <;> cases abnormal <;> cases serious <;>
    simp [article115Paragraph2, FactStatus.or, FactStatus.and] at h ⊢

@[legal_model] def article117 :
    LegalModel (FactStatus → FactStatus → FineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_022", "2023-04-01"⟩ 117 "1"
        "违反本法规定，黄河流域水库管理单位不执行黄河流域管理机构的水沙调度指令的，由黄河流域管理机构及其所属管理机构责令改正，给予警告，并处二万元以上十万元以下罚款；情节严重的，并处十万元以上五十万元以下罚款；对直接负责的主管人员和其他直接责任人员依法给予处分。"
     methods := [.literal]
     conclusion := "黄河流域水库管理单位不执行黄河流域管理机构的水沙调度指令的，并处二万元以上十万元以下罚款；情节严重的，并处十万元以上五十万元以下罚款；并触发对直接负责的主管人员和其他直接责任人员的处分。"
     scopeNote := "只核第117条罚款区间与处分触发；责令改正与给予警告不在本结论内，处分触发不以情节严重为门控。"
     externalFacts := ["黄河流域水库管理单位是否不执行黄河流域管理机构的水沙调度指令",
       "是否情节严重"] },
   fun conduct serious =>
     ⟨match conduct, serious with
      | .established, .negated => some ⟨2000000, 10000000, false⟩
      | .established, .established => some ⟨10000000, 50000000, false⟩
      | _, _ => none, conduct⟩⟩
theorem article117_established :
    (article117.expected .established .negated).fine = some ⟨2000000, 10000000, false⟩ ∧
      (article117.expected .established .established).fine = some ⟨10000000, 50000000, false⟩ ∧
      (article117.expected .established .negated).trigger = .established := by
  decide
theorem article117_gates :
    (article117.expected .negated .established).fine = none ∧
      (article117.expected .established .undetermined).fine = none ∧
      (article117.expected .established .undetermined).trigger = .established ∧
      (article117.expected .undetermined .established).trigger = .undetermined := by
  decide
theorem article117_fine_characterization (conduct serious : FactStatus)
    (range : FineRange) :
    (article117.expected conduct serious).fine = some range ↔
      (conduct = .established ∧ serious = .negated ∧ range = ⟨2000000, 10000000, false⟩) ∨
      (conduct = .established ∧ serious = .established ∧ range = ⟨10000000, 50000000, false⟩) := by
  cases conduct <;> cases serious <;> simp [article117, eq_comm]
theorem article117_trigger_iff (conduct serious : FactStatus) :
    (article117.expected conduct serious).trigger = .established ↔
      conduct = .established := by
  cases conduct <;> cases serious <;> simp [article117]

/-- 处分触发的完整三态等式与否定充要，未定格不得改作否定。 -/
theorem article117_trigger_eq (conduct serious : FactStatus) :
    (article117.expected conduct serious).trigger = conduct ∧
      ((article117.expected conduct serious).trigger = .negated ↔
        conduct = .negated) ∧
      (article117.expected .undetermined .negated).trigger = .undetermined ∧
      (article117.expected .negated .negated).trigger = .negated := by
  cases conduct <;> cases serious <;> simp [article117]

@[legal_model] def article118 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_022", "2023-04-01"⟩ 118 "1"
        "违反本法规定，有下列行为之一的，由县级以上地方人民政府水行政主管部门或者黄河流域管理机构及其所属管理机构责令停止违法行为，限期拆除违法建筑物、构筑物或者恢复原状，处五万元以上五十万元以下罚款；逾期不拆除或者不恢复原状的，强制拆除或者代为恢复原状，所需费用由违法者承担："
     methods := [.literal]
     conclusion := "有第118条列举行为之一的，处五万元以上五十万元以下罚款；逾期不拆除或者不恢复原状的，触发强制拆除或者代为恢复原状。"
     scopeNote := "只核第118条罚款区间与强制拆除触发；列举行为按镜像条件字段逐项入参、引文止于冒号，责令停止、限期拆除恢复原状与所需费用不在本结论内。"
     externalFacts := ["是否在河道、湖泊管理范围内建设妨碍行洪的建筑物、构筑物或者从事影响河势稳定、危害河岸堤防安全和其他妨碍河道行洪的活动",
       "是否违法利用、占用黄河流域河道、湖泊水域和岸线",
       "是否建设跨河、穿河、穿堤、临河的工程设施，降低行洪和调蓄能力或者缩小水域面积，未建设等效替代工程或者采取其他功能补救措施",
       "是否侵占黄河备用入海流路",
       "是否逾期不拆除或者不恢复原状"] },
   fun floodplain shoreline crossing reserve overdue =>
     let conduct := ((floodplain.or shoreline).or crossing).or reserve
     ⟨match conduct with
      | .established => some ⟨5000000, 50000000, false⟩
      | _ => none, conduct.and overdue⟩⟩
theorem article118_established :
    (article118.expected .established .negated .negated .negated .negated).fine =
        some ⟨5000000, 50000000, false⟩ ∧
      (article118.expected .negated .negated .negated .established .established).trigger =
        .established := by
  decide
theorem article118_gates :
    (article118.expected .negated .negated .negated .negated .established).fine = none ∧
      (article118.expected .established .undetermined .negated .negated .undetermined).fine =
        some ⟨5000000, 50000000, false⟩ ∧
      (article118.expected .established .undetermined .negated .negated .undetermined).trigger =
        .undetermined := by
  decide
theorem article118_fine_characterization
    (floodplain shoreline crossing reserve overdue : FactStatus) (range : FineRange) :
    (article118.expected floodplain shoreline crossing reserve overdue).fine = some range ↔
      (floodplain = .established ∨ shoreline = .established ∨ crossing = .established ∨
          reserve = .established) ∧ range = ⟨5000000, 50000000, false⟩ := by
  cases floodplain <;> cases shoreline <;> cases crossing <;> cases reserve <;>
    cases overdue <;> simp [article118, FactStatus.or, FactStatus.and, eq_comm]
theorem article118_trigger_iff
    (floodplain shoreline crossing reserve overdue : FactStatus) :
    (article118.expected floodplain shoreline crossing reserve overdue).trigger =
        .established ↔
      (floodplain = .established ∨ shoreline = .established ∨ crossing = .established ∨
          reserve = .established) ∧ overdue = .established := by
  cases floodplain <;> cases shoreline <;> cases crossing <;> cases reserve <;>
    cases overdue <;> simp [article118, FactStatus.or, FactStatus.and]

/-- 强制拆除触发的完整三态等式与否定充要，未定格不得改作否定。 -/
theorem article118_trigger_eq
    (floodplain shoreline crossing reserve overdue : FactStatus) :
    (article118.expected floodplain shoreline crossing reserve overdue).trigger =
        (((floodplain.or shoreline).or crossing).or reserve).and overdue ∧
      ((article118.expected floodplain shoreline crossing reserve overdue).trigger =
          .negated ↔
        (floodplain = .negated ∧ shoreline = .negated ∧ crossing = .negated ∧
            reserve = .negated) ∨ overdue = .negated) ∧
      (article118.expected .negated .negated .negated .established
          .undetermined).trigger = .undetermined ∧
      (article118.expected .negated .negated .negated .established
          .negated).trigger = .negated := by
  cases floodplain <;> cases shoreline <;> cases crossing <;> cases reserve <;>
    cases overdue <;> simp [article118, FactStatus.or, FactStatus.and]

end CnLaw.Semantics.Ecology.YellowRiver.PenaltyTiers
