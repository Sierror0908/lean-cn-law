import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国测绘法》第51、52、53、54、55、56、
# 第57条第1款、第58、59、60、61、62、63条 ·
# 罚款档次与处罚触发

2017年4月27日修订，2017-07-01施行（版本键
2017-07-01，与既有 SurveyingMapping 模块一致），
全法共68条。原文逐字核对仓库固定镜像的逐条
规范层（CnLawNational.N.Administrative.S018）。

本专题只核十三条：第51条外国组织或者个人
未经批准或者未合作擅自测绘的一般档与情节
严重档罚款、限期出境或者驱逐出境触发；
第52条擅自建立相对独立平面坐标系统或者
采用不符合国家标准数据建立地理信息系统的
罚款上限；第53条卫星导航定位基准站未报
备案逾期不改正罚款；第54条基准站建设和
运行维护不符合国家标准、要求罚款与逾期
没收相关设备触发；第55条未取得资质证书
擅自测绘、以欺骗手段取得资质证书测绘的
约定报酬倍数罚款与情节严重没收测绘工具
触发；第56条测绘单位三类行为倍数罚款与
情节严重吊销触发；第57条第1款招标单位
两类行为约定报酬二倍以下罚款；第58条
中标单位转让测绘项目倍数罚款与情节严重
吊销触发；第59条未取得执业资格擅自测绘
所在单位违法所得二倍以下罚款与情节严重
没收测绘工具触发；第60条不汇交测绘成果
资料的出资人重测费用倍数罚款、承担国家
投资项目单位罚款与六个月内仍不汇交吊销
触发；第61条擅自发布重要地理信息数据
罚款上限；第62条地图与互联网地图服务
不符合地图管理规定的转致处罚触发；
第63条测绘成果质量不合格的情节严重停业
整顿并处降低资质等级或者吊销触发与造成
损失赔偿触发。

既有登记第8、27、29、34、36、37、41、42、
43、44、45、64、65条不重证，故本专题不含
该十三条；第50条工作人员处分、第57条第2款
招标单位工作人员处分不在本专题内。

金额约定：罚款区间界限、测绘约定报酬、
违法所得与重测所需费用均以整数分计，档次
含本数；「可以并处……以下」只核上限档、
下限记零，是否并处的裁量不在结论内。
责令停止违法行为、警告、责令改正、没收
违法所得和测绘成果、处分等非金额后果不在
本专题结论内；限期出境或者驱逐出境、没收
相关设备或者测绘工具、吊销测绘资质证书、
停业整顿并处降低资质等级或者吊销、赔偿与
转致处罚只核触发结论，不建模为必然执行，
择一裁量不在结论内。情节严重未定时，凡
罚款档次随之变化的区间无结果，不把未定
当作不严重；不随情节严重变化的罚款区间
不受污染。并列触发情形各有独立三态入参，
已确立分支不被其他分支未定污染。区间
无结果只表示本条触发未成立或者尚不能
确定，不编码为零罚款。约定报酬、违法所得
或者重测所需费用为负时相应罚款无结果，
但不污染不参与该计算的触发结论。
-/

namespace CnLaw.Semantics.Administrative.SurveyingMapping.PenaltyTiers
open CnLaw CnLaw.Organization

/-- 罚款区间：下限与上限，均以整数分计，含本数。 -/
@[legal_model] structure FineRange where
  floorCents : Nat
  ceilingCents : Nat
  deriving DecidableEq, Repr

/-- 罚款区间与附加后果（没收、吊销、出境等）触发结论。 -/
@[legal_model] structure FineAdditionalResult where
  fine : Option FineRange
  additionalConsequence : FactStatus
  deriving DecidableEq, Repr

/-- 第63条情节严重后果与造成损失赔偿两项触发结论。 -/
@[legal_model] structure Article63Result where
  seriousConsequence : FactStatus
  compensation : FactStatus
  deriving DecidableEq, Repr


@[legal_model] def article51 :
    LegalModel (FactStatus → FactStatus → FineAdditionalResult) :=
  ⟨{ source := .inEdition ⟨"cn_04_018", "2017-07-01"⟩ 51 "1"
        "责令停止违法行为，没收违法所得、测绘成果和测绘工具，并处十万元以上五十万元以下的罚款；情节严重的，并处五十万元以上一百万元以下的罚款，限期出境或者驱逐出境；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "外国的组织或者个人未经批准，或者未与中华人民共和国有关部门、单位合作，擅自从事测绘活动时，罚款为十万元以上五十万元以下，情节严重时为五十万元以上一百万元以下并触发限期出境或者驱逐出境。"
     scopeNote := "只核第51条罚款区间与出境触发；镜像引文自后果句起，主体与行为由外部事实逐项给出；责令停止违法行为、没收违法所得、测绘成果和测绘工具不在本结论内，限期出境或者驱逐出境的择一裁量不在结论内；情节严重未定时罚款档次尚不能确定、区间无结果，不把未定当作不严重。"
     externalFacts := ["是否为外国的组织或者个人且未经批准，或者未与中华人民共和国有关部门、单位合作，擅自从事测绘活动",
       "是否情节严重"] },
   fun conduct serious =>
     ⟨match conduct, serious with
      | .established, .established => some ⟨50000000, 100000000⟩
      | .established, .negated => some ⟨10000000, 50000000⟩
      | _, _ => none,
      conduct.and serious⟩⟩


theorem article51_tiers_adjoin :
    (article51.expected .established .negated).fine =
        some ⟨10000000, 50000000⟩ ∧
      (article51.expected .established .established).fine =
        some ⟨50000000, 100000000⟩ ∧
      (article51.expected .established .established).additionalConsequence =
        .established ∧
      (50000000 : Nat) = 50000000 := by
  decide

theorem article51_gates :
    (article51.expected .negated .established).fine = none ∧
      (article51.expected .undetermined .established).fine = none ∧
      (article51.expected .established .undetermined).fine = none ∧
      (article51.expected .established .undetermined).additionalConsequence =
        .undetermined ∧
      (article51.expected .established .negated).additionalConsequence =
        .negated := by
  decide

theorem article51_fine_characterization
    (conduct serious : FactStatus) (range : FineRange) :
    (article51.expected conduct serious).fine = some range ↔
      conduct = .established ∧
        ((serious = .negated ∧ range = ⟨10000000, 50000000⟩) ∨
          (serious = .established ∧ range = ⟨50000000, 100000000⟩)) := by
  cases conduct <;> cases serious <;> simp [article51, eq_comm]

theorem article51_additional_iff
    (conduct serious : FactStatus) :
    (article51.expected conduct serious).additionalConsequence =
        .established ↔
      conduct = .established ∧ serious = .established := by
  cases conduct <;> cases serious <;> simp [article51, FactStatus.and]

theorem article51_additional_negated_iff
    (conduct serious : FactStatus) :
    (article51.expected conduct serious).additionalConsequence =
        .negated ↔
      conduct = .negated ∨ serious = .negated := by
  cases conduct <;> cases serious <;> simp [article51, FactStatus.and]

theorem article51_additional_undetermined_iff
    (conduct serious : FactStatus) :
    (article51.expected conduct serious).additionalConsequence =
        .undetermined ↔
      (conduct = .established ∧ serious = .undetermined) ∨
        (conduct = .undetermined ∧ serious = .established) ∨
        (conduct = .undetermined ∧ serious = .undetermined) := by
  cases conduct <;> cases serious <;> simp [article51, FactStatus.and]

@[legal_model] def article52 :
    LegalModel (FactStatus → FactStatus → Option FineRange) :=
  ⟨{ source := .inEdition ⟨"cn_04_018", "2017-07-01"⟩ 52 "1"
        "给予警告，责令改正，可以并处五十万元以下的罚款；对直接负责的主管人员和其他直接责任人员，依法给予处分。"
     methods := [.literal]
     conclusion := "未经批准擅自建立相对独立的平面坐标系统，或者采用不符合国家标准的基础地理信息数据建立地理信息系统时，可以并处五十万元以下的罚款。"
     scopeNote := "只核第52条罚款上限档；镜像引文自后果句起，两类行为由外部事实逐项给出；警告、责令改正与处分不在本结论内，是否并处的裁量不在结论内，下限记零只表示上限档。"
     externalFacts := ["是否未经批准擅自建立相对独立的平面坐标系统",
       "是否采用不符合国家标准的基础地理信息数据建立地理信息系统"] },
   fun conduct1 conduct2 =>
     match (conduct1.or conduct2) with
     | .established => some ⟨0, 50000000⟩
     | _ => none⟩


theorem article52_each_conduct_independent :
    article52.expected .established .undetermined = some ⟨0, 50000000⟩ ∧
      article52.expected .undetermined .established = some ⟨0, 50000000⟩ := by
  exact ⟨rfl, rfl⟩

theorem article52_gates :
    article52.expected .negated .negated = none ∧
      article52.expected .undetermined .negated = none := by
  exact ⟨rfl, rfl⟩

theorem article52_fine_characterization
    (conduct1 conduct2 : FactStatus) (range : FineRange) :
    article52.expected conduct1 conduct2 = some range ↔
      (conduct1 = .established ∨
        conduct2 = .established) ∧
        range = ⟨0, 50000000⟩ := by
  cases conduct1 <;> cases conduct2 <;> simp [article52, FactStatus.or, eq_comm]

theorem article52_ceiling_relation :
    article52.expected .established .undetermined =
        some ⟨0, 50000000⟩ ∧
      (50000000 : Nat) = 50000000 := by
  decide

@[legal_model] def article53 :
    LegalModel (FactStatus → FactStatus → Option FineRange) :=
  ⟨{ source := .inEdition ⟨"cn_04_018", "2017-07-01"⟩ 53 "1"
        "违反本法规定，卫星导航定位基准站建设单位未报备案的，给予警告，责令限期改正；逾期不改正的，处十万元以上三十万元以下的罚款；对直接负责的主管人员和其他直接责任人员，依法给予处分。"
     methods := [.literal]
     conclusion := "卫星导航定位基准站建设单位未报备案且逾期不改正时，罚款为十万元以上三十万元以下。"
     scopeNote := "只核第53条逾期罚款区间；警告、责令限期改正与处分不在本结论内；未报备案或者逾期不改正任一未确立时区间无结果，未定不编码为不罚款。"
     externalFacts := ["卫星导航定位基准站建设单位是否未报备案",
       "是否逾期不改正"] },
   fun conduct overdue =>
     match conduct.and overdue with
     | .established => some ⟨10000000, 30000000⟩
     | _ => none⟩


theorem article53_established :
    article53.expected .established .established =
        some ⟨10000000, 30000000⟩ ∧
      (30000000 : Nat) = 3 * 10000000 := by
  decide

theorem article53_gates :
    article53.expected .negated .established = none ∧
      article53.expected .established .negated = none ∧
      article53.expected .undetermined .established = none ∧
      article53.expected .established .undetermined = none := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem article53_fine_characterization
    (conduct overdue : FactStatus) (range : FineRange) :
    article53.expected conduct overdue = some range ↔
      conduct = .established ∧ overdue = .established ∧
        range = ⟨10000000, 30000000⟩ := by
  cases conduct <;> cases overdue <;> simp [article53, FactStatus.and, eq_comm]

theorem article53_tier_relation :
    article53.expected .established .established =
        some ⟨10000000, 30000000⟩ ∧
      (10000000 : Nat) < 30000000 := by
  decide

@[legal_model] def article54 :
    LegalModel (FactStatus → FactStatus → FineAdditionalResult) :=
  ⟨{ source := .inEdition ⟨"cn_04_018", "2017-07-01"⟩ 54 "1"
        "违反本法规定，卫星导航定位基准站的建设和运行维护不符合国家标准、要求的，给予警告，责令限期改正，没收违法所得和测绘成果，并处三十万元以上五十万元以下的罚款；逾期不改正的，没收相关设备；对直接负责的主管人员和其他直接责任人员，依法给予处分；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "卫星导航定位基准站的建设和运行维护不符合国家标准、要求时，罚款为三十万元以上五十万元以下；逾期不改正时触发没收相关设备。"
     scopeNote := "只核第54条罚款区间与逾期没收相关设备触发；警告、责令限期改正、没收违法所得和测绘成果与处分不在本结论内；逾期未定时没收触发未定，不污染已成立的罚款区间。"
     externalFacts := ["卫星导航定位基准站的建设和运行维护是否不符合国家标准、要求",
       "是否逾期不改正"] },
   fun conduct overdue =>
     ⟨match conduct with
      | .established => some ⟨30000000, 50000000⟩
      | _ => none,
      conduct.and overdue⟩⟩


theorem article54_established :
    (article54.expected .established .undetermined).fine =
        some ⟨30000000, 50000000⟩ ∧
      (article54.expected .established .established).additionalConsequence =
        .established ∧
      (50000000 : Nat) < 2 * 30000000 := by
  decide

theorem article54_gates :
    (article54.expected .negated .established).fine = none ∧
      (article54.expected .undetermined .established).fine = none ∧
      (article54.expected .established .undetermined).additionalConsequence =
        .undetermined ∧
      (article54.expected .established .negated).additionalConsequence =
        .negated := by
  decide

theorem article54_fine_characterization
    (conduct overdue : FactStatus) (range : FineRange) :
    (article54.expected conduct overdue).fine = some range ↔
      conduct = .established ∧ range = ⟨30000000, 50000000⟩ := by
  cases conduct <;> cases overdue <;> simp [article54, eq_comm]

theorem article54_additional_iff
    (conduct overdue : FactStatus) :
    (article54.expected conduct overdue).additionalConsequence =
        .established ↔
      conduct = .established ∧ overdue = .established := by
  cases conduct <;> cases overdue <;> simp [article54, FactStatus.and]

theorem article54_additional_negated_iff
    (conduct overdue : FactStatus) :
    (article54.expected conduct overdue).additionalConsequence =
        .negated ↔
      conduct = .negated ∨ overdue = .negated := by
  cases conduct <;> cases overdue <;> simp [article54, FactStatus.and]

theorem article54_additional_undetermined_iff
    (conduct overdue : FactStatus) :
    (article54.expected conduct overdue).additionalConsequence =
        .undetermined ↔
      (conduct = .established ∧ overdue = .undetermined) ∨
        (conduct = .undetermined ∧ overdue = .established) ∨
        (conduct = .undetermined ∧ overdue = .undetermined) := by
  cases conduct <;> cases overdue <;> simp [article54, FactStatus.and]

@[legal_model] def article55Paragraph1 :
    LegalModel (FactStatus → FactStatus → Int → FineAdditionalResult) :=
  ⟨{ source := .inEdition ⟨"cn_04_018", "2017-07-01"⟩ 55 "1"
        "违反本法规定，未取得测绘资质证书，擅自从事测绘活动的，责令停止违法行为，没收违法所得和测绘成果，并处测绘约定报酬一倍以上二倍以下的罚款；情节严重的，没收测绘工具。"
     methods := [.literal]
     conclusion := "未取得测绘资质证书擅自从事测绘活动时，罚款为测绘约定报酬一倍以上二倍以下；情节严重时触发没收测绘工具。"
     scopeNote := "只核第55条第1款倍数罚款区间与情节严重没收测绘工具触发；责令停止违法行为、没收违法所得和测绘成果不在本结论内；测绘约定报酬以整数分计，为负时罚款无结果但不污染没收触发；情节严重未定时触发未定，不污染罚款区间。"
     externalFacts := ["是否未取得测绘资质证书，擅自从事测绘活动",
       "是否情节严重",
       "测绘约定报酬（整数分）"] },
   fun conduct serious amountCents =>
     let gate := conduct
     ⟨match gate with
      | .established =>
          if 0 ≤ amountCents then
            some ⟨amountCents.toNat, 2 * amountCents.toNat⟩
          else none
      | _ => none,
      gate.and serious⟩⟩


theorem article55Paragraph1_tiers_adjoin :
    (article55Paragraph1.expected .established .undetermined 1000000).fine =
        some ⟨1000000, 2000000⟩ ∧
      (article55Paragraph1.expected .established .undetermined 0).fine = some ⟨0, 0⟩ ∧
      (2000000 : Nat) = 2 * 1000000 := by
  decide

theorem article55Paragraph1_gates :
    (article55Paragraph1.expected .negated .established 1000000).fine = none ∧
      (article55Paragraph1.expected .undetermined .established 1000000).fine = none ∧
      (article55Paragraph1.expected .established .undetermined (-1)).fine = none ∧
      (article55Paragraph1.expected .established .established (-1)).additionalConsequence =
        .established ∧
      (article55Paragraph1.expected .established .undetermined 1000000).additionalConsequence =
        .undetermined := by
  decide

theorem article55Paragraph1_fine_characterization
    (conduct serious : FactStatus)
    (amountCents : Int) (range : FineRange) :
    (article55Paragraph1.expected conduct serious amountCents).fine = some range ↔
      conduct = .established ∧ 0 ≤ amountCents ∧
        range = ⟨amountCents.toNat, 2 * amountCents.toNat⟩ := by
  cases conduct <;> cases serious <;> simp [article55Paragraph1, eq_comm] <;>
    intro _ <;> exact ⟨Eq.symm, Eq.symm⟩

theorem article55Paragraph1_additional_iff
    (conduct serious : FactStatus)
    (amountCents : Int) :
    (article55Paragraph1.expected conduct serious amountCents).additionalConsequence =
        .established ↔
      conduct = .established ∧ serious = .established := by
  cases conduct <;> cases serious <;> simp [article55Paragraph1, FactStatus.and]

theorem article55Paragraph1_additional_negated_iff
    (conduct serious : FactStatus)
    (amountCents : Int) :
    (article55Paragraph1.expected conduct serious amountCents).additionalConsequence =
        .negated ↔
      conduct = .negated ∨ serious = .negated := by
  cases conduct <;> cases serious <;> simp [article55Paragraph1, FactStatus.and]

theorem article55Paragraph1_additional_undetermined_iff
    (conduct serious : FactStatus)
    (amountCents : Int) :
    (article55Paragraph1.expected conduct serious amountCents).additionalConsequence =
        .undetermined ↔
      (conduct = .established ∧ serious = .undetermined) ∨
        (conduct = .undetermined ∧ serious = .established) ∨
        (conduct = .undetermined ∧ serious = .undetermined) := by
  cases conduct <;> cases serious <;> simp [article55Paragraph1, FactStatus.and]

@[legal_model] def article55Paragraph2 :
    LegalModel (FactStatus → FactStatus → Int → FineAdditionalResult) :=
  ⟨{ source := .inEdition ⟨"cn_04_018", "2017-07-01"⟩ 55 "2"
        "以欺骗手段取得测绘资质证书从事测绘活动的，吊销测绘资质证书，没收违法所得和测绘成果，并处测绘约定报酬一倍以上二倍以下的罚款；情节严重的，没收测绘工具。"
     methods := [.literal]
     conclusion := "以欺骗手段取得测绘资质证书从事测绘活动时，罚款为测绘约定报酬一倍以上二倍以下；情节严重时触发没收测绘工具。"
     scopeNote := "只核第55条第2款倍数罚款区间与情节严重没收测绘工具触发；吊销测绘资质证书、没收违法所得和测绘成果不在本结论内；测绘约定报酬以整数分计，为负时罚款无结果但不污染没收触发；情节严重未定时触发未定，不污染罚款区间。"
     externalFacts := ["是否以欺骗手段取得测绘资质证书从事测绘活动",
       "是否情节严重",
       "测绘约定报酬（整数分）"] },
   fun conduct serious amountCents =>
     let gate := conduct
     ⟨match gate with
      | .established =>
          if 0 ≤ amountCents then
            some ⟨amountCents.toNat, 2 * amountCents.toNat⟩
          else none
      | _ => none,
      gate.and serious⟩⟩


theorem article55Paragraph2_tiers_adjoin :
    (article55Paragraph2.expected .established .undetermined 1000000).fine =
        some ⟨1000000, 2000000⟩ ∧
      (article55Paragraph2.expected .established .undetermined 0).fine = some ⟨0, 0⟩ ∧
      (2000000 : Nat) = 2 * 1000000 := by
  decide

theorem article55Paragraph2_gates :
    (article55Paragraph2.expected .negated .established 1000000).fine = none ∧
      (article55Paragraph2.expected .undetermined .established 1000000).fine = none ∧
      (article55Paragraph2.expected .established .undetermined (-1)).fine = none ∧
      (article55Paragraph2.expected .established .established (-1)).additionalConsequence =
        .established ∧
      (article55Paragraph2.expected .established .undetermined 1000000).additionalConsequence =
        .undetermined := by
  decide

theorem article55Paragraph2_fine_characterization
    (conduct serious : FactStatus)
    (amountCents : Int) (range : FineRange) :
    (article55Paragraph2.expected conduct serious amountCents).fine = some range ↔
      conduct = .established ∧ 0 ≤ amountCents ∧
        range = ⟨amountCents.toNat, 2 * amountCents.toNat⟩ := by
  cases conduct <;> cases serious <;> simp [article55Paragraph2, eq_comm] <;>
    intro _ <;> exact ⟨Eq.symm, Eq.symm⟩

theorem article55Paragraph2_additional_iff
    (conduct serious : FactStatus)
    (amountCents : Int) :
    (article55Paragraph2.expected conduct serious amountCents).additionalConsequence =
        .established ↔
      conduct = .established ∧ serious = .established := by
  cases conduct <;> cases serious <;> simp [article55Paragraph2, FactStatus.and]

theorem article55Paragraph2_additional_negated_iff
    (conduct serious : FactStatus)
    (amountCents : Int) :
    (article55Paragraph2.expected conduct serious amountCents).additionalConsequence =
        .negated ↔
      conduct = .negated ∨ serious = .negated := by
  cases conduct <;> cases serious <;> simp [article55Paragraph2, FactStatus.and]

theorem article55Paragraph2_additional_undetermined_iff
    (conduct serious : FactStatus)
    (amountCents : Int) :
    (article55Paragraph2.expected conduct serious amountCents).additionalConsequence =
        .undetermined ↔
      (conduct = .established ∧ serious = .undetermined) ∨
        (conduct = .undetermined ∧ serious = .established) ∨
        (conduct = .undetermined ∧ serious = .undetermined) := by
  cases conduct <;> cases serious <;> simp [article55Paragraph2, FactStatus.and]

@[legal_model] def article56 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Int → FineAdditionalResult) :=
  ⟨{ source := .inEdition ⟨"cn_04_018", "2017-07-01"⟩ 56 "1"
        "违反本法规定，测绘单位有下列行为之一的，责令停止违法行为，没收违法所得和测绘成果，处测绘约定报酬一倍以上二倍以下的罚款，并可以责令停业整顿或者降低测绘资质等级；情节严重的，吊销测绘资质证书："
     methods := [.literal]
     conclusion := "测绘单位有第56条所列三类行为之一时，罚款为测绘约定报酬一倍以上二倍以下；情节严重时触发吊销测绘资质证书。"
     scopeNote := "只核第56条倍数罚款区间与情节严重吊销触发；责令停止违法行为、没收违法所得和测绘成果、可以责令停业整顿或者降低测绘资质等级的裁量不在本结论内；三类行为逐项独立入参；测绘约定报酬以整数分计，为负时罚款无结果但不污染吊销触发；情节严重未定时触发未定。"
     externalFacts := ["测绘单位是否超越资质等级许可的范围从事测绘活动",
       "测绘单位是否以其他测绘单位的名义从事测绘活动",
       "测绘单位是否允许其他单位以本单位的名义从事测绘活动",
       "是否情节严重",
       "测绘约定报酬（整数分）"] },
   fun conduct1 conduct2 conduct3 serious amountCents =>
     let gate := ((conduct1.or conduct2).or conduct3)
     ⟨match gate with
      | .established =>
          if 0 ≤ amountCents then
            some ⟨amountCents.toNat, 2 * amountCents.toNat⟩
          else none
      | _ => none,
      gate.and serious⟩⟩


theorem article56_tiers_adjoin :
    (article56.expected .established .undetermined .undetermined .undetermined 1000000).fine =
        some ⟨1000000, 2000000⟩ ∧
      (article56.expected .established .undetermined .undetermined .undetermined 0).fine = some ⟨0, 0⟩ ∧
      (2000000 : Nat) = 2 * 1000000 := by
  decide

theorem article56_gates :
    (article56.expected .negated .negated .negated .established 1000000).fine = none ∧
      (article56.expected .undetermined .negated .negated .established 1000000).fine = none ∧
      (article56.expected .established .undetermined .undetermined .undetermined (-1)).fine = none ∧
      (article56.expected .established .undetermined .undetermined .established (-1)).additionalConsequence =
        .established ∧
      (article56.expected .established .undetermined .undetermined .undetermined 1000000).additionalConsequence =
        .undetermined := by
  decide

theorem article56_fine_characterization
    (conduct1 conduct2 conduct3 serious : FactStatus)
    (amountCents : Int) (range : FineRange) :
    (article56.expected conduct1 conduct2 conduct3 serious amountCents).fine = some range ↔
      (conduct1 = .established ∨
        conduct2 = .established ∨
        conduct3 = .established) ∧ 0 ≤ amountCents ∧
        range = ⟨amountCents.toNat, 2 * amountCents.toNat⟩ := by
  cases conduct1 <;> cases conduct2 <;> cases conduct3 <;> cases serious <;> simp [article56, FactStatus.or, FactStatus.and, eq_comm] <;>
    intro _ <;> exact ⟨Eq.symm, Eq.symm⟩

theorem article56_additional_iff
    (conduct1 conduct2 conduct3 serious : FactStatus)
    (amountCents : Int) :
    (article56.expected conduct1 conduct2 conduct3 serious amountCents).additionalConsequence =
        .established ↔
      (conduct1 = .established ∨
        conduct2 = .established ∨
        conduct3 = .established) ∧ serious = .established := by
  cases conduct1 <;> cases conduct2 <;> cases conduct3 <;> cases serious <;> simp [article56, FactStatus.or, FactStatus.and]

theorem article56_additional_negated_iff
    (conduct1 conduct2 conduct3 serious : FactStatus)
    (amountCents : Int) :
    (article56.expected conduct1 conduct2 conduct3 serious amountCents).additionalConsequence =
        .negated ↔
      (conduct1 = .negated ∧ conduct2 = .negated ∧
        conduct3 = .negated) ∨ serious = .negated := by
  cases conduct1 <;> cases conduct2 <;> cases conduct3 <;> cases serious <;>
    simp [article56, FactStatus.or, FactStatus.and]

theorem article56_additional_undetermined_iff
    (conduct1 conduct2 conduct3 serious : FactStatus)
    (amountCents : Int) :
    (article56.expected conduct1 conduct2 conduct3 serious amountCents).additionalConsequence =
        .undetermined ↔
      (serious = .undetermined ∧
        (conduct1 = .established ∨ conduct2 = .established ∨
          conduct3 = .established)) ∨
        (serious = .established ∧
          conduct1 ≠ .established ∧ conduct2 ≠ .established ∧
            conduct3 ≠ .established ∧
          (conduct1 = .undetermined ∨ conduct2 = .undetermined ∨
            conduct3 = .undetermined)) ∨
        (serious = .undetermined ∧
          conduct1 ≠ .established ∧ conduct2 ≠ .established ∧
            conduct3 ≠ .established ∧
          (conduct1 = .undetermined ∨ conduct2 = .undetermined ∨
            conduct3 = .undetermined)) := by
  cases conduct1 <;> cases conduct2 <;> cases conduct3 <;> cases serious <;>
    simp [article56, FactStatus.or, FactStatus.and]

theorem article56_each_conduct_serious_undetermined :
    article56.expected .negated .established .negated .undetermined 100 =
        ⟨some ⟨100, 200⟩, .undetermined⟩ ∧
      article56.expected .negated .negated .established .undetermined 100 =
        ⟨some ⟨100, 200⟩, .undetermined⟩ ∧
      article56.expected .established .negated .negated .undetermined 100 =
        ⟨some ⟨100, 200⟩, .undetermined⟩ ∧
      article56.expected .negated .established .negated .undetermined (-1) =
        ⟨none, .undetermined⟩ ∧
      article56.expected .negated .negated .established .established (-1) =
        ⟨none, .established⟩ ∧
      article56.expected .negated .established .negated .negated 100 =
        ⟨some ⟨100, 200⟩, .negated⟩ := by
  decide

@[legal_model] def article57Paragraph1 :
    LegalModel (FactStatus → FactStatus → Int → Option FineRange) :=
  ⟨{ source := .inEdition ⟨"cn_04_018", "2017-07-01"⟩ 57 "1"
        "违反本法规定，测绘项目的招标单位让不具有相应资质等级的测绘单位中标，或者让测绘单位低于测绘成本中标的，责令改正，可以处测绘约定报酬二倍以下的罚款。"
     methods := [.literal]
     conclusion := "测绘项目的招标单位让不具有相应资质等级的测绘单位中标，或者让测绘单位低于测绘成本中标时，可以处测绘约定报酬二倍以下的罚款。"
     scopeNote := "只核第57条第1款罚款上限档；责令改正不在本结论内，是否处罚的裁量不在结论内，下限记零只表示上限档；两类行为逐项独立入参；测绘约定报酬以整数分计，为负时罚款无结果。"
     externalFacts := ["测绘项目的招标单位是否让不具有相应资质等级的测绘单位中标",
       "测绘项目的招标单位是否让测绘单位低于测绘成本中标",
       "测绘约定报酬（整数分）"] },
   fun conduct1 conduct2 amountCents =>
     match (conduct1.or conduct2) with
     | .established =>
         if 0 ≤ amountCents then
           some ⟨0, 2 * amountCents.toNat⟩
         else none
     | _ => none⟩


theorem article57Paragraph1_each_conduct_independent :
    article57Paragraph1.expected .established .undetermined 1000000 =
        some ⟨0, 2000000⟩ ∧
      article57Paragraph1.expected .undetermined .established 1000000 =
        some ⟨0, 2000000⟩ ∧
      article57Paragraph1.expected .established .undetermined 0 =
        some ⟨0, 0⟩ := by
  decide

theorem article57Paragraph1_gates :
    article57Paragraph1.expected .negated .negated 1000000 = none ∧
      article57Paragraph1.expected .undetermined .negated 1000000 = none ∧
      article57Paragraph1.expected .established .undetermined (-1) = none := by
  decide

theorem article57Paragraph1_fine_characterization
    (conduct1 conduct2 : FactStatus)
    (amountCents : Int) (range : FineRange) :
    article57Paragraph1.expected conduct1 conduct2 amountCents =
        some range ↔
      (conduct1 = .established ∨ conduct2 = .established) ∧
        0 ≤ amountCents ∧
        range = ⟨0, 2 * amountCents.toNat⟩ := by
  cases conduct1 <;> cases conduct2 <;>
    simp [article57Paragraph1, FactStatus.or, eq_comm] <;>
    intro _ <;> exact ⟨Eq.symm, Eq.symm⟩

theorem article57Paragraph1_ceiling_relation :
    article57Paragraph1.expected .established .undetermined 500000 =
        some ⟨0, 1000000⟩ ∧
      (1000000 : Nat) = 2 * 500000 := by
  decide

@[legal_model] def article58 :
    LegalModel (FactStatus → FactStatus → Int → FineAdditionalResult) :=
  ⟨{ source := .inEdition ⟨"cn_04_018", "2017-07-01"⟩ 58 "1"
        "违反本法规定，中标的测绘单位向他人转让测绘项目的，责令改正，没收违法所得，处测绘约定报酬一倍以上二倍以下的罚款，并可以责令停业整顿或者降低测绘资质等级；情节严重的，吊销测绘资质证书。"
     methods := [.literal]
     conclusion := "中标的测绘单位向他人转让测绘项目时，罚款为测绘约定报酬一倍以上二倍以下；情节严重时触发吊销测绘资质证书。"
     scopeNote := "只核第58条倍数罚款区间与情节严重吊销触发；责令改正、没收违法所得、可以责令停业整顿或者降低测绘资质等级的裁量不在本结论内；测绘约定报酬以整数分计，为负时罚款无结果但不污染吊销触发；情节严重未定时触发未定。"
     externalFacts := ["中标的测绘单位是否向他人转让测绘项目",
       "是否情节严重",
       "测绘约定报酬（整数分）"] },
   fun conduct serious amountCents =>
     let gate := conduct
     ⟨match gate with
      | .established =>
          if 0 ≤ amountCents then
            some ⟨amountCents.toNat, 2 * amountCents.toNat⟩
          else none
      | _ => none,
      gate.and serious⟩⟩


theorem article58_tiers_adjoin :
    (article58.expected .established .undetermined 1000000).fine =
        some ⟨1000000, 2000000⟩ ∧
      (article58.expected .established .undetermined 0).fine = some ⟨0, 0⟩ ∧
      (2000000 : Nat) = 2 * 1000000 := by
  decide

theorem article58_gates :
    (article58.expected .negated .established 1000000).fine = none ∧
      (article58.expected .undetermined .established 1000000).fine = none ∧
      (article58.expected .established .undetermined (-1)).fine = none ∧
      (article58.expected .established .established (-1)).additionalConsequence =
        .established ∧
      (article58.expected .established .undetermined 1000000).additionalConsequence =
        .undetermined := by
  decide

theorem article58_fine_characterization
    (conduct serious : FactStatus)
    (amountCents : Int) (range : FineRange) :
    (article58.expected conduct serious amountCents).fine = some range ↔
      conduct = .established ∧ 0 ≤ amountCents ∧
        range = ⟨amountCents.toNat, 2 * amountCents.toNat⟩ := by
  cases conduct <;> cases serious <;> simp [article58, eq_comm] <;>
    intro _ <;> exact ⟨Eq.symm, Eq.symm⟩

theorem article58_additional_iff
    (conduct serious : FactStatus)
    (amountCents : Int) :
    (article58.expected conduct serious amountCents).additionalConsequence =
        .established ↔
      conduct = .established ∧ serious = .established := by
  cases conduct <;> cases serious <;> simp [article58, FactStatus.and]

theorem article58_additional_negated_iff
    (conduct serious : FactStatus)
    (amountCents : Int) :
    (article58.expected conduct serious amountCents).additionalConsequence =
        .negated ↔
      conduct = .negated ∨ serious = .negated := by
  cases conduct <;> cases serious <;> simp [article58, FactStatus.and]

theorem article58_additional_undetermined_iff
    (conduct serious : FactStatus)
    (amountCents : Int) :
    (article58.expected conduct serious amountCents).additionalConsequence =
        .undetermined ↔
      (conduct = .established ∧ serious = .undetermined) ∨
        (conduct = .undetermined ∧ serious = .established) ∨
        (conduct = .undetermined ∧ serious = .undetermined) := by
  cases conduct <;> cases serious <;> simp [article58, FactStatus.and]

@[legal_model] def article59 :
    LegalModel (FactStatus → FactStatus → Int → FineAdditionalResult) :=
  ⟨{ source := .inEdition ⟨"cn_04_018", "2017-07-01"⟩ 59 "1"
        "违反本法规定，未取得测绘执业资格，擅自从事测绘活动的，责令停止违法行为，没收违法所得和测绘成果，对其所在单位可以处违法所得二倍以下的罚款；情节严重的，没收测绘工具；造成损失的，依法承担赔偿责任。"
     methods := [.literal]
     conclusion := "未取得测绘执业资格擅自从事测绘活动时，对其所在单位可以处违法所得二倍以下的罚款；情节严重时触发没收测绘工具。"
     scopeNote := "只核第59条所在单位罚款上限档与情节严重没收测绘工具触发；责令停止违法行为、没收违法所得和测绘成果、造成损失的赔偿不在本结论内，是否处罚的裁量不在结论内，下限记零只表示上限档；违法所得以整数分计，为负时罚款无结果但不污染没收触发；情节严重未定时触发未定。"
     externalFacts := ["是否未取得测绘执业资格，擅自从事测绘活动",
       "是否情节严重",
       "违法所得（整数分）"] },
   fun conduct serious amountCents =>
     ⟨match conduct with
      | .established =>
          if 0 ≤ amountCents then
            some ⟨0, 2 * amountCents.toNat⟩
          else none
      | _ => none,
      conduct.and serious⟩⟩


theorem article59_tiers_adjoin :
    (article59.expected .established .undetermined 1000000).fine =
        some ⟨0, 2000000⟩ ∧
      (article59.expected .established .undetermined 0).fine =
        some ⟨0, 0⟩ ∧
      (2000000 : Nat) = 2 * 1000000 := by
  decide

theorem article59_gates :
    (article59.expected .negated .established 1000000).fine = none ∧
      (article59.expected .undetermined .established 1000000).fine = none ∧
      (article59.expected .established .undetermined (-1)).fine = none ∧
      (article59.expected .established .established (-1)).additionalConsequence =
        .established ∧
      (article59.expected .established .undetermined 1000000).additionalConsequence =
        .undetermined := by
  decide

theorem article59_fine_characterization
    (conduct serious : FactStatus)
    (amountCents : Int) (range : FineRange) :
    (article59.expected conduct serious amountCents).fine = some range ↔
      conduct = .established ∧ 0 ≤ amountCents ∧
        range = ⟨0, 2 * amountCents.toNat⟩ := by
  cases conduct <;> cases serious <;> simp [article59, eq_comm] <;>
    intro _ <;> exact ⟨Eq.symm, Eq.symm⟩

theorem article59_additional_iff
    (conduct serious : FactStatus) (amountCents : Int) :
    (article59.expected conduct serious amountCents).additionalConsequence =
        .established ↔
      conduct = .established ∧ serious = .established := by
  cases conduct <;> cases serious <;> simp [article59, FactStatus.and]

theorem article59_additional_negated_iff
    (conduct serious : FactStatus) (amountCents : Int) :
    (article59.expected conduct serious amountCents).additionalConsequence =
        .negated ↔
      conduct = .negated ∨ serious = .negated := by
  cases conduct <;> cases serious <;> simp [article59, FactStatus.and]

theorem article59_additional_undetermined_iff
    (conduct serious : FactStatus) (amountCents : Int) :
    (article59.expected conduct serious amountCents).additionalConsequence =
        .undetermined ↔
      (conduct = .established ∧ serious = .undetermined) ∨
        (conduct = .undetermined ∧ serious = .established) ∨
        (conduct = .undetermined ∧ serious = .undetermined) := by
  cases conduct <;> cases serious <;> simp [article59, FactStatus.and]

@[legal_model] def article60Investor :
    LegalModel (FactStatus → Int → Option FineRange) :=
  ⟨{ source := .inEdition ⟨"cn_04_018", "2017-07-01"⟩ 60 "1"
        "违反本法规定，不汇交测绘成果资料的，责令限期汇交；测绘项目出资人逾期不汇交的，处重测所需费用一倍以上二倍以下的罚款；"
     methods := [.literal]
     conclusion := "测绘项目出资人逾期不汇交测绘成果资料时，罚款为重测所需费用一倍以上二倍以下。"
     scopeNote := "只核第60条出资人罚款区间；责令限期汇交不在本结论内；镜像将本条分为两句，本模型引第一句、承担国家投资项目单位部分见下一模型；重测所需费用以整数分计，为负时罚款无结果。"
     externalFacts := ["测绘项目出资人是否逾期不汇交测绘成果资料",
       "重测所需费用（整数分）"] },
   fun investor amountCents =>
     match investor with
     | .established =>
         if 0 ≤ amountCents then
           some ⟨amountCents.toNat, 2 * amountCents.toNat⟩
         else none
     | _ => none⟩


theorem article60Investor_tiers_adjoin :
    article60Investor.expected .established 1000000 =
        some ⟨1000000, 2000000⟩ ∧
      article60Investor.expected .established 0 = some ⟨0, 0⟩ ∧
      (2000000 : Nat) = 2 * 1000000 := by
  decide

theorem article60Investor_gates :
    article60Investor.expected .negated 1000000 = none ∧
      article60Investor.expected .undetermined 1000000 = none ∧
      article60Investor.expected .established (-1) = none := by
  decide

theorem article60Investor_fine_characterization
    (investor : FactStatus)
    (amountCents : Int) (range : FineRange) :
    article60Investor.expected investor amountCents = some range ↔
      investor = .established ∧ 0 ≤ amountCents ∧
        range = ⟨amountCents.toNat, 2 * amountCents.toNat⟩ := by
  cases investor <;> simp [article60Investor, eq_comm] <;>
    intro _ <;> exact ⟨Eq.symm, Eq.symm⟩

theorem article60Investor_ceiling_relation :
    article60Investor.expected .established 500000 =
        some ⟨500000, 1000000⟩ ∧
      (1000000 : Nat) = 2 * 500000 := by
  decide

@[legal_model] def article60Unit :
    LegalModel (FactStatus → FactStatus → FineAdditionalResult) :=
  ⟨{ source := .inEdition ⟨"cn_04_018", "2017-07-01"⟩ 60 "1"
        "承担国家投资的测绘项目的单位逾期不汇交的，处五万元以上二十万元以下的罚款，并处暂扣测绘资质证书，自暂扣测绘资质证书之日起六个月内仍不汇交的，吊销测绘资质证书；对直接负责的主管人员和其他直接责任人员，依法给予处分。"
     methods := [.literal]
     conclusion := "承担国家投资的测绘项目的单位逾期不汇交测绘成果资料时，罚款为五万元以上二十万元以下；自暂扣测绘资质证书之日起六个月内仍不汇交时触发吊销测绘资质证书。"
     scopeNote := "只核第60条承担国家投资项目单位罚款区间与吊销触发；暂扣测绘资质证书与处分不在本结论内；镜像将本条分为两句，本模型引第二句、出资人部分见上一模型；六个月内仍不汇交为按公历期间计算的外部事实，不计算起算日与届满日，六个月内仍不汇交未定时吊销触发未定、不污染罚款区间。"
     externalFacts := ["承担国家投资的测绘项目的单位是否逾期不汇交测绘成果资料",
       "是否自暂扣测绘资质证书之日起六个月内仍不汇交"] },
   fun unit still =>
     ⟨match unit with
      | .established => some ⟨5000000, 20000000⟩
      | _ => none,
      unit.and still⟩⟩


theorem article60Unit_established :
    (article60Unit.expected .established .undetermined).fine =
        some ⟨5000000, 20000000⟩ ∧
      (article60Unit.expected .established .established).additionalConsequence =
        .established ∧
      (20000000 : Nat) = 4 * 5000000 := by
  decide

theorem article60Unit_gates :
    (article60Unit.expected .negated .established).fine = none ∧
      (article60Unit.expected .undetermined .established).fine = none ∧
      (article60Unit.expected .established .undetermined).additionalConsequence =
        .undetermined ∧
      (article60Unit.expected .established .negated).additionalConsequence =
        .negated := by
  decide

theorem article60Unit_fine_characterization
    (unit still : FactStatus) (range : FineRange) :
    (article60Unit.expected unit still).fine = some range ↔
      unit = .established ∧ range = ⟨5000000, 20000000⟩ := by
  cases unit <;> cases still <;> simp [article60Unit, eq_comm]

theorem article60Unit_additional_iff
    (unit still : FactStatus) :
    (article60Unit.expected unit still).additionalConsequence =
        .established ↔
      unit = .established ∧ still = .established := by
  cases unit <;> cases still <;> simp [article60Unit, FactStatus.and]

theorem article60Unit_additional_negated_iff
    (unit still : FactStatus) :
    (article60Unit.expected unit still).additionalConsequence =
        .negated ↔
      unit = .negated ∨ still = .negated := by
  cases unit <;> cases still <;> simp [article60Unit, FactStatus.and]

theorem article60Unit_additional_undetermined_iff
    (unit still : FactStatus) :
    (article60Unit.expected unit still).additionalConsequence =
        .undetermined ↔
      (unit = .established ∧ still = .undetermined) ∨
        (unit = .undetermined ∧ still = .established) ∨
        (unit = .undetermined ∧ still = .undetermined) := by
  cases unit <;> cases still <;> simp [article60Unit, FactStatus.and]

@[legal_model] def article61 :
    LegalModel (FactStatus → Option FineRange) :=
  ⟨{ source := .inEdition ⟨"cn_04_018", "2017-07-01"⟩ 61 "1"
        "违反本法规定，擅自发布中华人民共和国领域和中华人民共和国管辖的其他海域的重要地理信息数据的，给予警告，责令改正，可以并处五十万元以下的罚款；对直接负责的主管人员和其他直接责任人员，依法给予处分；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "擅自发布中华人民共和国领域和中华人民共和国管辖的其他海域的重要地理信息数据时，可以并处五十万元以下的罚款。"
     scopeNote := "只核第61条罚款上限档；警告、责令改正与处分不在本结论内，是否并处的裁量不在结论内，下限记零只表示上限档。"
     externalFacts := ["是否擅自发布中华人民共和国领域和中华人民共和国管辖的其他海域的重要地理信息数据"] },
   fun conduct1 =>
     match conduct1 with
     | .established => some ⟨0, 50000000⟩
     | _ => none⟩


theorem article61_each_conduct_independent :
    article61.expected .established = some ⟨0, 50000000⟩ := by
  exact rfl

theorem article61_gates :
    article61.expected .negated = none ∧
      article61.expected .undetermined = none := by
  exact ⟨rfl, rfl⟩

theorem article61_fine_characterization
    (conduct1 : FactStatus) (range : FineRange) :
    article61.expected conduct1 = some range ↔
      (conduct1 = .established) ∧
        range = ⟨0, 50000000⟩ := by
  cases conduct1 <;> simp [article61, eq_comm]

theorem article61_ceiling_relation :
    article61.expected .established =
        some ⟨0, 50000000⟩ ∧
      (50000000 : Nat) = 50000000 := by
  decide

@[legal_model] def article62 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_018", "2017-07-01"⟩ 62 "1"
        "违反本法规定，编制、出版、展示、登载、更新的地图或者互联网地图服务不符合国家有关地图管理规定的，依法给予行政处罚、处分；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "编制、出版、展示、登载、更新的地图或者互联网地图服务不符合国家有关地图管理规定时，触发依法给予行政处罚、处分。"
     scopeNote := "只核第62条转致处罚触发；行政处罚、处分的具体种类与幅度依其他规定，不在本结论内；六类情形逐项独立入参，已确立分支不被其他分支未定污染。"
     externalFacts := ["编制的地图是否不符合国家有关地图管理规定",
       "出版的地图是否不符合国家有关地图管理规定",
       "展示的地图是否不符合国家有关地图管理规定",
       "登载的地图是否不符合国家有关地图管理规定",
       "更新的地图是否不符合国家有关地图管理规定",
       "互联网地图服务是否不符合国家有关地图管理规定"] },
   fun conduct1 conduct2 conduct3 conduct4 conduct5 conduct6 =>
     (((((conduct1.or conduct2).or conduct3).or conduct4).or conduct5).or conduct6)⟩


theorem article62_each_conduct_independent :
    article62.expected .established .undetermined .undetermined .undetermined .undetermined .undetermined = .established ∧
      article62.expected .undetermined .established .undetermined .undetermined .undetermined .undetermined = .established ∧
      article62.expected .undetermined .undetermined .established .undetermined .undetermined .undetermined = .established ∧
      article62.expected .undetermined .undetermined .undetermined .established .undetermined .undetermined = .established ∧
      article62.expected .undetermined .undetermined .undetermined .undetermined .established .undetermined = .established ∧
      article62.expected .undetermined .undetermined .undetermined .undetermined .undetermined .established = .established := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem article62_gates :
    article62.expected .negated .negated .negated .negated .negated .negated =
        .negated ∧
      article62.expected .undetermined .negated .negated .negated .negated .negated =
        .undetermined := by
  exact ⟨rfl, rfl⟩

theorem article62_established_iff
    (conduct1 conduct2 conduct3 conduct4 conduct5 conduct6 : FactStatus) :
    article62.expected conduct1 conduct2 conduct3 conduct4 conduct5 conduct6 =
        .established ↔
      conduct1 = .established ∨ conduct2 = .established ∨
        conduct3 = .established ∨ conduct4 = .established ∨
        conduct5 = .established ∨ conduct6 = .established := by
  cases conduct1 <;> cases conduct2 <;> cases conduct3 <;>
    cases conduct4 <;> cases conduct5 <;> cases conduct6 <;>
    decide

theorem article62_negated_iff
    (conduct1 conduct2 conduct3 conduct4 conduct5 conduct6 : FactStatus) :
    article62.expected conduct1 conduct2 conduct3 conduct4 conduct5 conduct6 =
        .negated ↔
      conduct1 = .negated ∧ conduct2 = .negated ∧
        conduct3 = .negated ∧ conduct4 = .negated ∧
        conduct5 = .negated ∧ conduct6 = .negated := by
  cases conduct1 <;> cases conduct2 <;> cases conduct3 <;>
    cases conduct4 <;> cases conduct5 <;> cases conduct6 <;>
    decide

theorem article62_undetermined_iff
    (conduct1 conduct2 conduct3 conduct4 conduct5 conduct6 : FactStatus) :
    article62.expected conduct1 conduct2 conduct3 conduct4 conduct5 conduct6 =
        .undetermined ↔
      conduct1 ≠ .established ∧ conduct2 ≠ .established ∧
        conduct3 ≠ .established ∧ conduct4 ≠ .established ∧
        conduct5 ≠ .established ∧ conduct6 ≠ .established ∧
        (conduct1 = .undetermined ∨ conduct2 = .undetermined ∨
          conduct3 = .undetermined ∨ conduct4 = .undetermined ∨
          conduct5 = .undetermined ∨ conduct6 = .undetermined) := by
  cases conduct1 <;> cases conduct2 <;> cases conduct3 <;>
    cases conduct4 <;> cases conduct5 <;> cases conduct6 <;>
    decide

@[legal_model] def article63 :
    LegalModel (FactStatus → FactStatus → FactStatus → Article63Result) :=
  ⟨{ source := .inEdition ⟨"cn_04_018", "2017-07-01"⟩ 63 "1"
        "违反本法规定，测绘成果质量不合格的，责令测绘单位补测或者重测；情节严重的，责令停业整顿，并处降低测绘资质等级或者吊销测绘资质证书；造成损失的，依法承担赔偿责任。"
     methods := [.literal]
     conclusion := "测绘成果质量不合格且情节严重时，触发责令停业整顿，并处降低测绘资质等级或者吊销测绘资质证书；造成损失时触发依法承担赔偿责任。"
     scopeNote := "只核第63条情节严重后果与造成损失赔偿两项触发；责令补测或者重测不在本结论内，降低测绘资质等级或者吊销的择一裁量与赔偿数额不在结论内；情节严重未定时严重后果触发未定，不污染赔偿触发。"
     externalFacts := ["测绘成果质量是否不合格",
       "是否情节严重",
       "是否造成损失"] },
   fun conduct serious loss =>
     ⟨conduct.and serious, conduct.and loss⟩⟩


theorem article63_established :
    article63.expected .established .established .established =
        ⟨.established, .established⟩ ∧
      (article63.expected .established .undetermined .established).compensation =
        .established := by
  decide

theorem article63_gates :
    article63.expected .negated .established .established =
        ⟨.negated, .negated⟩ ∧
      (article63.expected .established .undetermined .negated).seriousConsequence =
        .undetermined ∧
      (article63.expected .established .negated .undetermined).compensation =
        .undetermined ∧
      (article63.expected .undetermined .established .established).seriousConsequence =
        .undetermined := by
  decide

theorem article63_serious_iff
    (conduct serious loss : FactStatus) :
    (article63.expected conduct serious loss).seriousConsequence =
        .established ↔
      conduct = .established ∧ serious = .established := by
  cases conduct <;> cases serious <;> cases loss <;>
    simp [article63, FactStatus.and]

theorem article63_compensation_iff
    (conduct serious loss : FactStatus) :
    (article63.expected conduct serious loss).compensation =
        .established ↔
      conduct = .established ∧ loss = .established := by
  cases conduct <;> cases serious <;> cases loss <;>
    simp [article63, FactStatus.and]

theorem article63_serious_negated_iff
    (conduct serious loss : FactStatus) :
    (article63.expected conduct serious loss).seriousConsequence =
        .negated ↔
      conduct = .negated ∨ serious = .negated := by
  cases conduct <;> cases serious <;> cases loss <;>
    simp [article63, FactStatus.and]

theorem article63_serious_undetermined_iff
    (conduct serious loss : FactStatus) :
    (article63.expected conduct serious loss).seriousConsequence =
        .undetermined ↔
      (conduct = .established ∧ serious = .undetermined) ∨
        (conduct = .undetermined ∧ serious = .established) ∨
        (conduct = .undetermined ∧ serious = .undetermined) := by
  cases conduct <;> cases serious <;> cases loss <;>
    simp [article63, FactStatus.and]

theorem article63_compensation_negated_iff
    (conduct serious loss : FactStatus) :
    (article63.expected conduct serious loss).compensation =
        .negated ↔
      conduct = .negated ∨ loss = .negated := by
  cases conduct <;> cases serious <;> cases loss <;>
    simp [article63, FactStatus.and]

theorem article63_compensation_undetermined_iff
    (conduct serious loss : FactStatus) :
    (article63.expected conduct serious loss).compensation =
        .undetermined ↔
      (conduct = .established ∧ loss = .undetermined) ∨
        (conduct = .undetermined ∧ loss = .established) ∨
        (conduct = .undetermined ∧ loss = .undetermined) := by
  cases conduct <;> cases serious <;> cases loss <;>
    simp [article63, FactStatus.and]


end CnLaw.Semantics.Administrative.SurveyingMapping.PenaltyTiers
