import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国核安全法》第78、80至84、87至89条 · 罚款触发门控与处罚触发

2017年9月1日通过，2018年1月1日起施行（版本键
2018-01-01），全法共94条。原文逐字核对仓库固定
镜像的逐条规范层（CnLawNational.N.Administrative.S066）。

本专题只核九条：第78条在规划限制区内建设可能
威胁核设施安全的易燃、易爆、腐蚀性物品的生产、
贮存设施或者人口密集场所的限期拆除、恢复原状
触发与罚款；第80条核设施营运单位列举情形的
责令改正、警告触发，情节严重的罚款，以及造成
环境污染逾期不采取治理措施时指定有能力的单位
代为履行、费用由污染者承担的触发；第81条核设施
营运单位未实施监测或者未按照规定报告监测结果
的罚款；第82条受委托的技术支持单位出具虚假
技术评价结论的单位与责任人员罚款及没收违法
所得触发；第83条列举情形的责令改正触发、单位与
责任人员罚款及没收违法所得触发；第84条核设施营运单位或者
核安全设备制造、安装、无损检验单位聘用未取得
相应资格证书人员从事与核设施安全专业技术有关
工作的责令改正触发与单位罚款，以及拒不改正时暂扣或者吊销
许可证触发与责任人员罚款；第87条核设施营运
单位列举情形的单位与责任人员罚款；第88条核设施
营运单位未按照规定公开相关信息时责令改正触发
与拒不改正的罚款；第89条从事核安全活动的单位
拒绝、阻挠依法进行的监督检查时责令改正触发、
可以处以的罚款区间与拒不改正时暂扣或者吊销
许可证触发。

既有登记第75、76、77、79、85、86、90、91、92、93条
不重证。既有模块 NuclearSafetyPenalties 已固定
第77至89条罚款数额区间并明示触发、裁量条件不在
该模块建模；本专题补齐上述九条未登记条文的
三态触发门控，数额区间与该模块一致。第94条
施行日期不在本专题内，不另写本地日期比较。

收窄披露：第80、83、87条镜像引文止于冒号，
列举各项原文未在镜像规范层逐项给出，本专题以
项次逐项独立入参，列举项原文待法学复核补齐；
第89条镜像引文止于「暂扣或者吊销其许可证；」，
其后分句不在本专题结论内。

金额约定：罚款区间以整数分计，档次含本数；
门控事实未确立时区间无结果，不编码为零罚款，
如第80条情节严重未确立时只有责令改正、给予
警告，不产生罚款区间；第89条「可以处」为裁量
罚款，区间表示裁量可处范围，不表示必然处以
罚款。责令改正、警告、限期拆除、恢复原状只核
触发；没收违法所得、代为履行费用承担、暂扣
或者吊销许可证只核触发。并列行为、并列主体、
列举情形逐项独立入参；附加事实未定时，可能
影响的区间或者触发保留无结果或者未定，且不
污染不依赖该事实的区间或者触发。
-/

namespace CnLaw.Semantics.Administrative.NuclearSafety.PenaltyTriggers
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

/-- 罚款区间与两项触发结论。 -/
@[legal_model] structure FineTwoTriggerResult where
  fine : Option FineRange
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  deriving DecidableEq, Repr

/-- 单位罚款区间、责任人员罚款区间与两项触发结论。 -/
@[legal_model] structure TwoFineTwoTriggerResult where
  unitFine : Option FineRange
  personFine : Option FineRange
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  deriving DecidableEq, Repr

/-- 单位罚款区间、责任人员罚款区间与一项触发结论。 -/
@[legal_model] structure TwoFineTriggerResult where
  unitFine : Option FineRange
  personFine : Option FineRange
  trigger : FactStatus
  deriving DecidableEq, Repr

@[legal_auxiliary "门控事实确立时才给出罚款区间，未确立时无结果不编码零罚款"]
def gatedFine (status : FactStatus) (floor ceiling : Int) :
    Option FineRange :=
  match status with
  | .established => some ⟨floor, ceiling⟩
  | _ => none

@[legal_auxiliary "门控罚款区间有结果的充要条件，供各条刻画证明"]
theorem gatedFine_eq_some_iff {status : FactStatus}
    {floor ceiling : Int} {range : FineRange} :
    gatedFine status floor ceiling = some range ↔
      status = .established ∧ range = ⟨floor, ceiling⟩ := by
  cases status <;> simp [gatedFine, eq_comm]

@[legal_auxiliary "三值析取确证条件，供并列行为独立入参的刻画证明"]
theorem factStatus_or_established_iff (a b : FactStatus) :
    (a.or b) = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.or]

@[legal_auxiliary "三值合取确证条件，供附加事实门控的刻画证明"]
theorem factStatus_and_established_iff (a b : FactStatus) :
    (a.and b) = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.and]

@[legal_auxiliary "三值析取否定条件，供并列行为触发否定刻画证明"]
theorem factStatus_or_negated_iff (a b : FactStatus) :
    (a.or b) = .negated ↔ a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> simp [FactStatus.or]

@[legal_auxiliary "三值析取未定条件，供并列行为触发未定刻画证明"]
theorem factStatus_or_undetermined_iff (a b : FactStatus) :
    (a.or b) = .undetermined ↔
      (a = .undetermined ∨ b = .undetermined) ∧
        a ≠ .established ∧ b ≠ .established := by
  cases a <;> cases b <;> simp [FactStatus.or]

@[legal_auxiliary "三值合取否定条件，供附加事实门控触发否定刻画证明"]
theorem factStatus_and_negated_iff (a b : FactStatus) :
    (a.and b) = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> simp [FactStatus.and]

@[legal_auxiliary "三值合取未定条件，供附加事实门控触发未定刻画证明"]
theorem factStatus_and_undetermined_iff (a b : FactStatus) :
    (a.and b) = .undetermined ↔
      (a = .undetermined ∨ b = .undetermined) ∧
        a ≠ .negated ∧ b ≠ .negated := by
  cases a <;> cases b <;> simp [FactStatus.and]

@[legal_model] def article78 :
    LegalModel (FactStatus → FactStatus → FineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_04_066", "2018-01-01"⟩ 78 "1"
        "违反本法规定，在规划限制区内建设可能威胁核设施安全的易燃、易爆、腐蚀性物品的生产、贮存设施或者人口密集场所的，由国务院核安全监督管理部门责令限期拆除，恢复原状，处十万元以上五十万元以下的罚款。"
     methods := [.literal]
     conclusion := "在规划限制区内建设可能威胁核设施安全的易燃、易爆、腐蚀性物品的生产、贮存设施或者人口密集场所的，触发责令限期拆除、恢复原状，并处十万元以上五十万元以下的罚款。"
     scopeNote := "只核第78条限期拆除、恢复原状触发与罚款区间；生产、贮存设施与人口密集场所两类建设对象逐项独立入参，拆除与恢复原状的执行不在本结论内。"
     externalFacts := ["是否在规划限制区内建设可能威胁核设施安全的易燃、易爆、腐蚀性物品的生产、贮存设施",
       "是否在规划限制区内建设可能威胁核设施安全的人口密集场所"] },
   fun facility venue =>
     ⟨gatedFine (facility.or venue) 10000000 50000000, facility.or venue⟩⟩
theorem article78_established :
    (article78.expected .established .negated).fine =
        some ⟨10000000, 50000000⟩ ∧
      (article78.expected .negated .established).fine =
        some ⟨10000000, 50000000⟩ ∧
      (article78.expected .negated .established).trigger =
        .established := by
  decide
theorem article78_gates :
    (article78.expected .negated .negated).fine = none ∧
      (article78.expected .negated .negated).trigger = .negated ∧
      (article78.expected .undetermined .negated).fine = none ∧
      (article78.expected .undetermined .negated).trigger =
        .undetermined ∧
      (article78.expected .established .undetermined).fine =
        some ⟨10000000, 50000000⟩ ∧
      (article78.expected .established .undetermined).trigger =
        .established := by
  decide
theorem article78_fine_characterization (facility venue : FactStatus) (range : FineRange) :
    (article78.expected facility venue).fine = some range ↔
      (facility = .established ∨ venue = .established) ∧
        range = ⟨10000000, 50000000⟩ := by
  change gatedFine (facility.or venue) 10000000 50000000 = some range ↔ _
  rw [gatedFine_eq_some_iff]
  simp [factStatus_or_established_iff]
theorem article78_trigger_iff (facility venue : FactStatus) :
    (article78.expected facility venue).trigger = .established ↔
      facility = .established ∨ venue = .established := by
  change (facility.or venue) = .established ↔ _
  simp [factStatus_or_established_iff]
theorem article78_trigger_negated_undetermined_iff
    (facility venue : FactStatus) :
    ((article78.expected facility venue).trigger = .negated ↔
      facility = .negated ∧ venue = .negated) ∧
    ((article78.expected facility venue).trigger = .undetermined ↔
      (facility = .undetermined ∨ venue = .undetermined) ∧
        facility ≠ .established ∧ venue ≠ .established) := by
  cases facility <;> cases venue <;> decide

@[legal_model] def article80 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus → FactStatus → FineTwoTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_04_066", "2018-01-01"⟩ 80 "1"
        "违反本法规定，核设施营运单位有下列情形之一的，由国务院核安全监督管理部门责令改正，给予警告；情节严重的，处五十万元以上二百万元以下的罚款；造成环境污染的，责令限期采取治理措施消除污染，逾期不采取措施的，指定有能力的单位代为履行，所需费用由污染者承担："
     methods := [.literal]
     conclusion := "核设施营运单位有列举情形之一的，触发责令改正、给予警告；情节严重的，处五十万元以上二百万元以下的罚款；造成环境污染且逾期不采取治理措施的，触发指定有能力的单位代为履行且所需费用由污染者承担。"
     scopeNote := "只核第80条责令改正、警告触发，情节严重罚款区间与代为履行费用承担触发；镜像引文止于冒号，列举五项以项次逐项独立入参、原文待法学复核补齐，情节严重未确立时不产生罚款区间、不编码为零罚款。"
     externalFacts := ["核设施营运单位是否有第80条列举第一项情形",
       "核设施营运单位是否有第80条列举第二项情形",
       "核设施营运单位是否有第80条列举第三项情形",
       "核设施营运单位是否有第80条列举第四项情形",
       "核设施营运单位是否有第80条列举第五项情形",
       "是否情节严重",
       "是否造成环境污染",
       "是否逾期不采取治理措施消除污染"] },
   fun item1 item2 item3 item4 item5 severe pollution overdue =>
     let listed := ((((item1.or item2).or item3).or item4).or item5)
    ⟨gatedFine (listed.and severe) 50000000 200000000, listed,
      listed.and (pollution.and overdue)⟩⟩
theorem article80_established :
    (article80.expected .established .negated .negated .negated
        .negated .established .negated .negated).fine =
        some ⟨50000000, 200000000⟩ ∧
      (article80.expected .negated .negated .negated .negated
        .established .negated .negated .negated).firstTrigger =
        .established ∧
      (article80.expected .negated .established .negated .negated
        .negated .negated .established .established).secondTrigger =
        .established := by
  decide
theorem article80_gates :
    (article80.expected .established .negated .negated .negated
        .negated .negated .negated .negated).fine = none ∧
      (article80.expected .established .negated .negated .negated
        .negated .negated .negated .negated).firstTrigger =
        .established ∧
      (article80.expected .established .negated .negated .negated
        .negated .undetermined .negated .negated).fine = none ∧
      (article80.expected .established .negated .negated .negated
        .negated .established .undetermined .established).fine =
        some ⟨50000000, 200000000⟩ ∧
      (article80.expected .established .negated .negated .negated
        .negated .established .undetermined .established).secondTrigger =
        .undetermined ∧
      (article80.expected .negated .negated .negated .negated
        .negated .established .established .established).fine = none ∧
      (article80.expected .negated .negated .negated .negated
        .negated .established .established .established).secondTrigger =
        .negated := by
  decide
theorem article80_fine_characterization (item1 item2 item3 item4 item5 severe pollution
    overdue : FactStatus) (range : FineRange) :
    (article80.expected item1 item2 item3 item4 item5 severe
        pollution overdue).fine = some range ↔
      (item1 = .established ∨ item2 = .established ∨
        item3 = .established ∨ item4 = .established ∨
        item5 = .established) ∧ severe = .established ∧
        range = ⟨50000000, 200000000⟩ := by
  change gatedFine (((((item1.or item2).or item3).or item4).or
        item5).and severe) 50000000 200000000 = some range ↔ _
  rw [gatedFine_eq_some_iff]
  simp [factStatus_or_established_iff, factStatus_and_established_iff, or_assoc, and_assoc, and_left_comm]
theorem article80_triggers_iff (item1 item2 item3 item4 item5 severe pollution
    overdue : FactStatus) :
    (article80.expected item1 item2 item3 item4 item5 severe
        pollution overdue).firstTrigger = .established ∧
      (article80.expected item1 item2 item3 item4 item5 severe
        pollution overdue).secondTrigger = .established ↔
      (item1 = .established ∨ item2 = .established ∨
        item3 = .established ∨ item4 = .established ∨
        item5 = .established) ∧ pollution = .established ∧
        overdue = .established := by
  change (((((item1.or item2).or item3).or item4).or item5) =
        .established ∧
      (((((item1.or item2).or item3).or item4).or item5).and
        (pollution.and overdue)) = .established) ↔ _
  simp [factStatus_or_established_iff, factStatus_and_established_iff, or_assoc, and_left_comm]
theorem article80_triggers_negated_undetermined_iff
    (item1 item2 item3 item4 item5 severe pollution
      overdue : FactStatus) :
    ((article80.expected item1 item2 item3 item4 item5 severe
        pollution overdue).firstTrigger = .negated ↔
      item1 = .negated ∧ item2 = .negated ∧ item3 = .negated ∧
        item4 = .negated ∧ item5 = .negated) ∧
    ((article80.expected item1 item2 item3 item4 item5 severe
        pollution overdue).firstTrigger = .undetermined ↔
      (item1 = .undetermined ∨ item2 = .undetermined ∨
        item3 = .undetermined ∨ item4 = .undetermined ∨
        item5 = .undetermined) ∧
        item1 ≠ .established ∧ item2 ≠ .established ∧
        item3 ≠ .established ∧ item4 ≠ .established ∧
        item5 ≠ .established) ∧
    ((article80.expected item1 item2 item3 item4 item5 severe
        pollution overdue).secondTrigger = .negated ↔
      (item1 = .negated ∧ item2 = .negated ∧ item3 = .negated ∧
        item4 = .negated ∧ item5 = .negated) ∨
        pollution = .negated ∨ overdue = .negated) ∧
    ((article80.expected item1 item2 item3 item4 item5 severe
        pollution overdue).secondTrigger = .undetermined ↔
      (((item1 = .undetermined ∨ item2 = .undetermined ∨
          item3 = .undetermined ∨ item4 = .undetermined ∨
          item5 = .undetermined) ∧
          item1 ≠ .established ∧ item2 ≠ .established ∧
          item3 ≠ .established ∧ item4 ≠ .established ∧
          item5 ≠ .established) ∨
        ((pollution = .undetermined ∨ overdue = .undetermined) ∧
          pollution ≠ .negated ∧ overdue ≠ .negated)) ∧
        ¬(item1 = .negated ∧ item2 = .negated ∧
          item3 = .negated ∧ item4 = .negated ∧
          item5 = .negated) ∧
        pollution ≠ .negated ∧ overdue ≠ .negated) := by
  change (((((item1.or item2).or item3).or item4).or item5) =
        .negated ↔ _) ∧
      (((((item1.or item2).or item3).or item4).or item5) =
        .undetermined ↔ _) ∧
      ((((((item1.or item2).or item3).or item4).or item5).and
        (pollution.and overdue)) = .negated ↔ _) ∧
      ((((((item1.or item2).or item3).or item4).or item5).and
        (pollution.and overdue)) = .undetermined ↔ _)
  cases item1 <;> cases item2 <;> cases item3 <;> cases item4 <;>
    cases item5 <;> cases pollution <;> cases overdue <;> decide

@[legal_model] def article81 :
    LegalModel (FactStatus → FactStatus → FineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_04_066", "2018-01-01"⟩ 81 "1"
        "违反本法规定，核设施营运单位未对核设施周围环境中所含的放射性核素的种类、浓度或者核设施流出物中的放射性核素总量实施监测，或者未按照规定报告监测结果的，由国务院环境保护主管部门或者所在地省、自治区、直辖市人民政府环境保护主管部门责令改正，处十万元以上五十万元以下的罚款。"
     methods := [.literal]
     conclusion := "核设施营运单位未对核设施周围环境中所含的放射性核素的种类、浓度或者核设施流出物中的放射性核素总量实施监测，或者未按照规定报告监测结果的，触发责令改正并处十万元以上五十万元以下的罚款。"
     scopeNote := "只核第81条责令改正触发与罚款区间；未实施监测与未按照规定报告监测结果逐项独立入参。"
     externalFacts := ["核设施营运单位是否未对核设施周围环境中所含的放射性核素的种类、浓度或者核设施流出物中的放射性核素总量实施监测",
       "核设施营运单位是否未按照规定报告监测结果"] },
   fun noMonitor noReport =>
     ⟨gatedFine (noMonitor.or noReport) 10000000 50000000,
      noMonitor.or noReport⟩⟩
theorem article81_established :
    (article81.expected .established .negated).fine =
        some ⟨10000000, 50000000⟩ ∧
      (article81.expected .negated .established).fine =
        some ⟨10000000, 50000000⟩ ∧
      (article81.expected .negated .established).trigger =
        .established := by
  decide
theorem article81_gates :
    (article81.expected .negated .negated).fine = none ∧
      (article81.expected .negated .negated).trigger = .negated ∧
      (article81.expected .undetermined .negated).fine = none ∧
      (article81.expected .undetermined .negated).trigger =
        .undetermined ∧
      (article81.expected .undetermined .established).fine =
        some ⟨10000000, 50000000⟩ := by
  decide
theorem article81_fine_characterization (noMonitor noReport : FactStatus) (range : FineRange) :
    (article81.expected noMonitor noReport).fine = some range ↔
      (noMonitor = .established ∨ noReport = .established) ∧
        range = ⟨10000000, 50000000⟩ := by
  change gatedFine (noMonitor.or noReport) 10000000 50000000 =
        some range ↔ _
  rw [gatedFine_eq_some_iff]
  simp [factStatus_or_established_iff]
theorem article81_trigger_iff (noMonitor noReport : FactStatus) :
    (article81.expected noMonitor noReport).trigger =
        .established ↔
      noMonitor = .established ∨ noReport = .established := by
  change (noMonitor.or noReport) = .established ↔ _
  simp [factStatus_or_established_iff]
theorem article81_trigger_negated_undetermined_iff
    (noMonitor noReport : FactStatus) :
    ((article81.expected noMonitor noReport).trigger = .negated ↔
      noMonitor = .negated ∧ noReport = .negated) ∧
    ((article81.expected noMonitor noReport).trigger =
        .undetermined ↔
      (noMonitor = .undetermined ∨ noReport = .undetermined) ∧
        noMonitor ≠ .established ∧ noReport ≠ .established) := by
  cases noMonitor <;> cases noReport <;> decide

@[legal_model] def article82 :
    LegalModel (FactStatus → FactStatus → TwoFineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_04_066", "2018-01-01"⟩ 82 "1"
        "违反本法规定，受委托的技术支持单位出具虚假技术评价结论的，由国务院核安全监督管理部门处二十万元以上一百万元以下的罚款；有违法所得的，没收违法所得；对直接负责的主管人员和其他直接责任人员处十万元以上二十万元以下的罚款。"
     methods := [.literal]
     conclusion := "受委托的技术支持单位出具虚假技术评价结论的，处二十万元以上一百万元以下的罚款，对直接负责的主管人员和其他直接责任人员处十万元以上二十万元以下的罚款；有违法所得的，触发没收违法所得。"
     scopeNote := "只核第82条单位与责任人员罚款区间及没收违法所得触发；责任人员罚款上限与单位罚款下限同为二十万元，端点相接。"
     externalFacts := ["受委托的技术支持单位是否出具虚假技术评价结论",
       "是否有违法所得"] },
   fun falseConclusion hasGains =>
     ⟨gatedFine falseConclusion 20000000 100000000,
      gatedFine falseConclusion 10000000 20000000,
      falseConclusion.and hasGains⟩⟩
theorem article82_established :
    (article82.expected .established .established).unitFine =
        some ⟨20000000, 100000000⟩ ∧
      (article82.expected .established .established).personFine =
        some ⟨10000000, 20000000⟩ ∧
      (article82.expected .established .established).trigger =
        .established ∧
      (article82.expected .established .negated).trigger = .negated := by
  decide
theorem article82_gates :
    (article82.expected .negated .established).unitFine = none ∧
      (article82.expected .negated .established).personFine = none ∧
      (article82.expected .negated .established).trigger = .negated ∧
      (article82.expected .undetermined .established).unitFine = none ∧
      (article82.expected .established .undetermined).unitFine =
        some ⟨20000000, 100000000⟩ ∧
      (article82.expected .established .undetermined).trigger =
        .undetermined := by
  decide
theorem article82_fines_characterization (falseConclusion hasGains : FactStatus)
    (unitRange personRange : FineRange) :
    (article82.expected falseConclusion hasGains).unitFine =
        some unitRange ∧
      (article82.expected falseConclusion hasGains).personFine =
        some personRange ↔
      falseConclusion = .established ∧
        unitRange = ⟨20000000, 100000000⟩ ∧
        personRange = ⟨10000000, 20000000⟩ := by
  change gatedFine falseConclusion 20000000 100000000 =
        some unitRange ∧
      gatedFine falseConclusion 10000000 20000000 =
        some personRange ↔ _
  rw [gatedFine_eq_some_iff, gatedFine_eq_some_iff]
  simp [and_assoc, and_left_comm]
theorem article82_trigger_iff (falseConclusion hasGains : FactStatus) :
    (article82.expected falseConclusion hasGains).trigger =
        .established ↔
      falseConclusion = .established ∧ hasGains = .established := by
  change (falseConclusion.and hasGains) = .established ↔ _
  simp [factStatus_and_established_iff]
theorem article82_trigger_negated_undetermined_iff
    (falseConclusion hasGains : FactStatus) :
    ((article82.expected falseConclusion hasGains).trigger =
        .negated ↔
      falseConclusion = .negated ∨ hasGains = .negated) ∧
    ((article82.expected falseConclusion hasGains).trigger =
        .undetermined ↔
      (falseConclusion = .undetermined ∨
        hasGains = .undetermined) ∧
        falseConclusion ≠ .negated ∧ hasGains ≠ .negated) := by
  cases falseConclusion <;> cases hasGains <;> decide

@[legal_model] def article83 :
    LegalModel (FactStatus → FactStatus → FactStatus → TwoFineTwoTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_04_066", "2018-01-01"⟩ 83 "1"
        "违反本法规定，有下列情形之一的，由国务院核安全监督管理部门责令改正，处五十万元以上一百万元以下的罚款；有违法所得的，没收违法所得；对直接负责的主管人员和其他直接责任人员处二万元以上十万元以下的罚款："
     methods := [.literal]
     conclusion := "有列举情形之一的，触发责令改正，处五十万元以上一百万元以下的罚款，对直接负责的主管人员和其他直接责任人员处二万元以上十万元以下的罚款；有违法所得的，触发没收违法所得。"
     scopeNote := "只核第83条责令改正触发、单位与责任人员罚款区间及没收违法所得触发；镜像引文止于冒号，列举两项以项次逐项独立入参、原文待法学复核补齐，责令改正独列为第一触发、不靠罚款区间存在反推。"
     externalFacts := ["是否有第83条列举第一项情形",
       "是否有第83条列举第二项情形",
       "是否有违法所得"] },
   fun item1 item2 hasGains =>
     ⟨gatedFine (item1.or item2) 50000000 100000000,
      gatedFine (item1.or item2) 2000000 10000000,
      item1.or item2,
      (item1.or item2).and hasGains⟩⟩
theorem article83_established :
    (article83.expected .established .negated .established).unitFine =
        some ⟨50000000, 100000000⟩ ∧
      (article83.expected .negated .established .negated).personFine =
        some ⟨2000000, 10000000⟩ ∧
      (article83.expected .established .negated .negated).firstTrigger =
        .established ∧
      (article83.expected .negated .established .established).secondTrigger =
        .established := by
  decide
theorem article83_gates :
    (article83.expected .negated .negated .established).unitFine =
        none ∧
      (article83.expected .negated .negated .established).firstTrigger =
        .negated ∧
      (article83.expected .negated .negated .established).secondTrigger =
        .negated ∧
      (article83.expected .undetermined .negated .negated).unitFine =
        none ∧
      (article83.expected .undetermined .negated .negated).firstTrigger =
        .undetermined ∧
      (article83.expected .undetermined .negated .negated).secondTrigger =
        .negated ∧
      (article83.expected .established .undetermined .undetermined).unitFine =
        some ⟨50000000, 100000000⟩ ∧
      (article83.expected .established .undetermined .undetermined).secondTrigger =
        .undetermined := by
  decide
theorem article83_fines_characterization (item1 item2 hasGains : FactStatus)
    (unitRange personRange : FineRange) :
    (article83.expected item1 item2 hasGains).unitFine =
        some unitRange ∧
      (article83.expected item1 item2 hasGains).personFine =
        some personRange ↔
      (item1 = .established ∨ item2 = .established) ∧
        unitRange = ⟨50000000, 100000000⟩ ∧
        personRange = ⟨2000000, 10000000⟩ := by
  change gatedFine (item1.or item2) 50000000 100000000 =
        some unitRange ∧
      gatedFine (item1.or item2) 2000000 10000000 =
        some personRange ↔ _
  rw [gatedFine_eq_some_iff, gatedFine_eq_some_iff]
  simp [factStatus_or_established_iff, and_assoc, and_left_comm]
theorem article83_triggers_iff (item1 item2 hasGains : FactStatus) :
    (article83.expected item1 item2 hasGains).firstTrigger =
        .established ∧
      (article83.expected item1 item2 hasGains).secondTrigger =
        .established ↔
      (item1 = .established ∨ item2 = .established) ∧
        hasGains = .established := by
  change (item1.or item2) = .established ∧
      ((item1.or item2).and hasGains) = .established ↔ _
  simp [factStatus_or_established_iff, factStatus_and_established_iff]
theorem article83_correction_eq (item1 item2 hasGains : FactStatus) :
    (article83.expected item1 item2 hasGains).firstTrigger =
      item1.or item2 := rfl
theorem article83_triggers_negated_undetermined_iff
    (item1 item2 hasGains : FactStatus) :
    ((article83.expected item1 item2 hasGains).firstTrigger =
        .negated ↔
      item1 = .negated ∧ item2 = .negated) ∧
    ((article83.expected item1 item2 hasGains).firstTrigger =
        .undetermined ↔
      (item1 = .undetermined ∨ item2 = .undetermined) ∧
        item1 ≠ .established ∧ item2 ≠ .established) ∧
    ((article83.expected item1 item2 hasGains).secondTrigger =
        .negated ↔
      (item1 = .negated ∧ item2 = .negated) ∨
        hasGains = .negated) ∧
    ((article83.expected item1 item2 hasGains).secondTrigger =
        .undetermined ↔
      (((item1 = .undetermined ∨ item2 = .undetermined) ∧
          item1 ≠ .established ∧ item2 ≠ .established) ∨
        hasGains = .undetermined) ∧
        ¬(item1 = .negated ∧ item2 = .negated) ∧
        hasGains ≠ .negated) := by
  cases item1 <;> cases item2 <;> cases hasGains <;> decide

@[legal_model] def article84 :
    LegalModel (FactStatus → FactStatus → FactStatus → TwoFineTwoTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_04_066", "2018-01-01"⟩ 84 "1"
        "违反本法规定，核设施营运单位或者核安全设备制造、安装、无损检验单位聘用未取得相应资格证书的人员从事与核设施安全专业技术有关的工作的，由国务院核安全监督管理部门责令改正，处十万元以上五十万元以下的罚款；拒不改正的，暂扣或者吊销许可证，对直接负责的主管人员和其他直接责任人员处二万元以上十万元以下的罚款。"
     methods := [.literal]
     conclusion := "核设施营运单位或者核安全设备制造、安装、无损检验单位聘用未取得相应资格证书的人员从事与核设施安全专业技术有关的工作的，触发责令改正，处十万元以上五十万元以下的罚款；拒不改正的，触发暂扣或者吊销许可证，并对直接负责的主管人员和其他直接责任人员处二万元以上十万元以下的罚款。"
     scopeNote := "只核第84条责令改正触发、单位罚款区间、拒不改正时暂扣或者吊销许可证触发与责任人员罚款区间；两类聘用主体逐项独立入参，责令改正独列为第一触发、对任意拒不改正事实保持，责任人员罚款按原文句式结构置于拒不改正分句内建模，是否以拒不改正为前提待法学复核。"
     externalFacts := ["核设施营运单位是否聘用未取得相应资格证书的人员从事与核设施安全专业技术有关的工作",
       "核安全设备制造、安装、无损检验单位是否聘用未取得相应资格证书的人员从事与核设施安全专业技术有关的工作",
       "是否拒不改正"] },
   fun operatorEmploy equipmentEmploy refuse =>
     ⟨gatedFine (operatorEmploy.or equipmentEmploy) 10000000 50000000,
      gatedFine ((operatorEmploy.or equipmentEmploy).and refuse)
        2000000 10000000,
      operatorEmploy.or equipmentEmploy,
      (operatorEmploy.or equipmentEmploy).and refuse⟩⟩
theorem article84_established :
    (article84.expected .established .negated .established).unitFine =
        some ⟨10000000, 50000000⟩ ∧
      (article84.expected .negated .established .established).personFine =
        some ⟨2000000, 10000000⟩ ∧
      (article84.expected .established .negated .negated).firstTrigger =
        .established ∧
      (article84.expected .negated .established .established).secondTrigger =
        .established ∧
      (article84.expected .established .negated .negated).personFine =
        none := by
  decide
theorem article84_gates :
    (article84.expected .negated .negated .established).unitFine =
        none ∧
      (article84.expected .negated .negated .established).firstTrigger =
        .negated ∧
      (article84.expected .negated .negated .established).secondTrigger =
        .negated ∧
      (article84.expected .undetermined .negated .negated).unitFine =
        none ∧
      (article84.expected .undetermined .negated .negated).firstTrigger =
        .undetermined ∧
      (article84.expected .undetermined .negated .negated).secondTrigger =
        .negated ∧
      (article84.expected .established .undetermined .undetermined).unitFine =
        some ⟨10000000, 50000000⟩ ∧
      (article84.expected .established .undetermined .undetermined).personFine =
        none ∧
      (article84.expected .established .undetermined .undetermined).secondTrigger =
        .undetermined := by
  decide
theorem article84_fines_characterization (operatorEmploy equipmentEmploy refuse : FactStatus)
    (unitRange personRange : FineRange) :
    (article84.expected operatorEmploy equipmentEmploy
        refuse).unitFine = some unitRange ∧
      (article84.expected operatorEmploy equipmentEmploy
        refuse).personFine = some personRange ↔
      (operatorEmploy = .established ∨
        equipmentEmploy = .established) ∧ refuse = .established ∧
        unitRange = ⟨10000000, 50000000⟩ ∧
        personRange = ⟨2000000, 10000000⟩ := by
  change gatedFine (operatorEmploy.or equipmentEmploy) 10000000
        50000000 = some unitRange ∧
      gatedFine ((operatorEmploy.or equipmentEmploy).and refuse)
        2000000 10000000 = some personRange ↔ _
  rw [gatedFine_eq_some_iff, gatedFine_eq_some_iff]
  simp [factStatus_or_established_iff, factStatus_and_established_iff, and_assoc, and_left_comm]
theorem article84_triggers_iff (operatorEmploy equipmentEmploy refuse : FactStatus) :
    (article84.expected operatorEmploy equipmentEmploy
        refuse).firstTrigger = .established ∧
      (article84.expected operatorEmploy equipmentEmploy
        refuse).secondTrigger = .established ↔
      (operatorEmploy = .established ∨
        equipmentEmploy = .established) ∧ refuse = .established := by
  change (operatorEmploy.or equipmentEmploy) = .established ∧
      ((operatorEmploy.or equipmentEmploy).and refuse) =
        .established ↔ _
  simp [factStatus_or_established_iff, factStatus_and_established_iff]
theorem article84_correction_eq (operatorEmploy equipmentEmploy
    refuse : FactStatus) :
    (article84.expected operatorEmploy equipmentEmploy
        refuse).firstTrigger =
      operatorEmploy.or equipmentEmploy := rfl
theorem article84_triggers_negated_undetermined_iff
    (operatorEmploy equipmentEmploy refuse : FactStatus) :
    ((article84.expected operatorEmploy equipmentEmploy
        refuse).firstTrigger = .negated ↔
      operatorEmploy = .negated ∧ equipmentEmploy = .negated) ∧
    ((article84.expected operatorEmploy equipmentEmploy
        refuse).firstTrigger = .undetermined ↔
      (operatorEmploy = .undetermined ∨
        equipmentEmploy = .undetermined) ∧
        operatorEmploy ≠ .established ∧
        equipmentEmploy ≠ .established) ∧
    ((article84.expected operatorEmploy equipmentEmploy
        refuse).secondTrigger = .negated ↔
      (operatorEmploy = .negated ∧ equipmentEmploy = .negated) ∨
        refuse = .negated) ∧
    ((article84.expected operatorEmploy equipmentEmploy
        refuse).secondTrigger = .undetermined ↔
      (((operatorEmploy = .undetermined ∨
            equipmentEmploy = .undetermined) ∧
          operatorEmploy ≠ .established ∧
          equipmentEmploy ≠ .established) ∨
        refuse = .undetermined) ∧
        ¬(operatorEmploy = .negated ∧
          equipmentEmploy = .negated) ∧
        refuse ≠ .negated) := by
  cases operatorEmploy <;> cases equipmentEmploy <;>
    cases refuse <;> decide

@[legal_model] def article87 :
    LegalModel (FactStatus → FactStatus → FactStatus → TwoFineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_04_066", "2018-01-01"⟩ 87 "1"
        "违反本法规定，核设施营运单位有下列情形之一的，由国务院核安全监督管理部门责令改正，处十万元以上五十万元以下的罚款；对直接负责的主管人员和其他直接责任人员，处二万元以上五万元以下的罚款："
     methods := [.literal]
     conclusion := "核设施营运单位有列举情形之一的，触发责令改正，处十万元以上五十万元以下的罚款，对直接负责的主管人员和其他直接责任人员处二万元以上五万元以下的罚款。"
     scopeNote := "只核第87条责令改正触发与单位、责任人员罚款区间；镜像引文止于冒号，列举三项以项次逐项独立入参、原文待法学复核补齐。"
     externalFacts := ["核设施营运单位是否有第87条列举第一项情形",
       "核设施营运单位是否有第87条列举第二项情形",
       "核设施营运单位是否有第87条列举第三项情形"] },
   fun item1 item2 item3 =>
     ⟨gatedFine ((item1.or item2).or item3) 10000000 50000000,
      gatedFine ((item1.or item2).or item3) 2000000 5000000,
      (item1.or item2).or item3⟩⟩
theorem article87_established :
    (article87.expected .established .negated .negated).unitFine =
        some ⟨10000000, 50000000⟩ ∧
      (article87.expected .negated .negated .established).personFine =
        some ⟨2000000, 5000000⟩ ∧
      (article87.expected .negated .established .negated).trigger =
        .established := by
  decide
theorem article87_gates :
    (article87.expected .negated .negated .negated).unitFine = none ∧
      (article87.expected .negated .negated .negated).trigger =
        .negated ∧
      (article87.expected .undetermined .negated .negated).unitFine =
        none ∧
      (article87.expected .undetermined .negated .negated).trigger =
        .undetermined ∧
      (article87.expected .undetermined .established .undetermined).unitFine =
        some ⟨10000000, 50000000⟩ := by
  decide
theorem article87_fines_characterization (item1 item2 item3 : FactStatus)
    (unitRange personRange : FineRange) :
    (article87.expected item1 item2 item3).unitFine =
        some unitRange ∧
      (article87.expected item1 item2 item3).personFine =
        some personRange ↔
      (item1 = .established ∨ item2 = .established ∨
        item3 = .established) ∧
        unitRange = ⟨10000000, 50000000⟩ ∧
        personRange = ⟨2000000, 5000000⟩ := by
  change gatedFine ((item1.or item2).or item3) 10000000 50000000 =
        some unitRange ∧
      gatedFine ((item1.or item2).or item3) 2000000 5000000 =
        some personRange ↔ _
  rw [gatedFine_eq_some_iff, gatedFine_eq_some_iff]
  simp [factStatus_or_established_iff, or_assoc, and_assoc, and_left_comm]
theorem article87_trigger_iff (item1 item2 item3 : FactStatus) :
    (article87.expected item1 item2 item3).trigger =
        .established ↔
      item1 = .established ∨ item2 = .established ∨
        item3 = .established := by
  change ((item1.or item2).or item3) = .established ↔ _
  simp [factStatus_or_established_iff, or_assoc]
theorem article87_trigger_negated_undetermined_iff
    (item1 item2 item3 : FactStatus) :
    ((article87.expected item1 item2 item3).trigger = .negated ↔
      item1 = .negated ∧ item2 = .negated ∧ item3 = .negated) ∧
    ((article87.expected item1 item2 item3).trigger =
        .undetermined ↔
      (item1 = .undetermined ∨ item2 = .undetermined ∨
        item3 = .undetermined) ∧
        item1 ≠ .established ∧ item2 ≠ .established ∧
        item3 ≠ .established) := by
  cases item1 <;> cases item2 <;> cases item3 <;> decide

@[legal_model] def article88 :
    LegalModel (FactStatus → FactStatus → FineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_04_066", "2018-01-01"⟩ 88 "1"
        "违反本法规定，核设施营运单位未按照规定公开相关信息的，由国务院核安全监督管理部门责令改正；拒不改正的，处十万元以上五十万元以下的罚款。"
     methods := [.literal]
     conclusion := "核设施营运单位未按照规定公开相关信息的，触发责令改正；拒不改正的，处十万元以上五十万元以下的罚款。"
     scopeNote := "只核第88条责令改正触发与拒不改正罚款区间；未公开相关信息未确立时拒不改正不单独产生罚款。"
     externalFacts := ["核设施营运单位是否未按照规定公开相关信息",
       "是否拒不改正"] },
   fun noDisclosure refuse =>
     ⟨gatedFine (noDisclosure.and refuse) 10000000 50000000,
      noDisclosure⟩⟩
theorem article88_established :
    (article88.expected .established .established).fine =
        some ⟨10000000, 50000000⟩ ∧
      (article88.expected .established .negated).fine = none ∧
      (article88.expected .established .negated).trigger =
        .established := by
  decide
theorem article88_gates :
    (article88.expected .negated .established).fine = none ∧
      (article88.expected .negated .established).trigger = .negated ∧
      (article88.expected .undetermined .established).fine = none ∧
      (article88.expected .undetermined .established).trigger =
        .undetermined ∧
      (article88.expected .established .undetermined).fine = none ∧
      (article88.expected .established .undetermined).trigger =
        .established := by
  decide
theorem article88_fine_characterization (noDisclosure refuse : FactStatus) (range : FineRange) :
    (article88.expected noDisclosure refuse).fine = some range ↔
      noDisclosure = .established ∧ refuse = .established ∧
        range = ⟨10000000, 50000000⟩ := by
  change gatedFine (noDisclosure.and refuse) 10000000 50000000 =
        some range ↔ _
  rw [gatedFine_eq_some_iff]
  simp [factStatus_and_established_iff, and_assoc]
theorem article88_trigger_iff (noDisclosure refuse : FactStatus) :
    (article88.expected noDisclosure refuse).trigger =
        .established ↔ noDisclosure = .established := by
  change noDisclosure = .established ↔ _
  simp
theorem article88_trigger_negated_undetermined_iff
    (noDisclosure refuse : FactStatus) :
    ((article88.expected noDisclosure refuse).trigger = .negated ↔
      noDisclosure = .negated) ∧
    ((article88.expected noDisclosure refuse).trigger =
        .undetermined ↔
      noDisclosure = .undetermined) := by
  cases noDisclosure <;> cases refuse <;> decide

@[legal_model] def article89 :
    LegalModel (FactStatus → FactStatus → FactStatus → FineTwoTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_04_066", "2018-01-01"⟩ 89 "1"
        "违反本法规定，对国务院核安全监督管理部门或者其他有关部门依法进行的监督检查，从事核安全活动的单位拒绝、阻挠的，由国务院核安全监督管理部门或者其他有关部门责令改正，可以处十万元以上五十万元以下的罚款；拒不改正的，暂扣或者吊销其许可证；"
     methods := [.literal]
     conclusion := "从事核安全活动的单位拒绝、阻挠依法进行的监督检查的，触发责令改正，可以处十万元以上五十万元以下的罚款；拒不改正的，触发暂扣或者吊销其许可证。"
     scopeNote := "只核第89条责令改正触发、可以处以的裁量罚款区间与拒不改正时暂扣或者吊销许可证触发；责令改正独列为第一触发、对任意拒不改正事实保持，不靠裁量区间存在与许可证触发反推，拒绝与阻挠逐项独立入参，镜像引文止于「暂扣或者吊销其许可证；」，其后分句不在本结论内，裁量区间不表示必然处以罚款。"
     externalFacts := ["从事核安全活动的单位是否拒绝依法进行的监督检查",
       "从事核安全活动的单位是否阻挠依法进行的监督检查",
       "是否拒不改正"] },
   fun refuseInspection obstruct refuseCorrection =>
     ⟨gatedFine (refuseInspection.or obstruct) 10000000 50000000,
      refuseInspection.or obstruct,
      (refuseInspection.or obstruct).and refuseCorrection⟩⟩
theorem article89_established :
    (article89.expected .established .negated .negated).fine =
        some ⟨10000000, 50000000⟩ ∧
      (article89.expected .established .negated .negated).firstTrigger =
        .established ∧
      (article89.expected .established .negated .negated).secondTrigger =
        .negated ∧
      (article89.expected .negated .established .established).secondTrigger =
        .established := by
  decide
theorem article89_gates :
    (article89.expected .negated .negated .negated).fine = none ∧
      (article89.expected .negated .negated .negated).firstTrigger =
        .negated ∧
      (article89.expected .negated .negated .negated).secondTrigger =
        .negated ∧
      (article89.expected .undetermined .negated .negated).fine = none ∧
      (article89.expected .undetermined .negated .negated).firstTrigger =
        .undetermined ∧
      (article89.expected .undetermined .negated .negated).secondTrigger =
        .negated ∧
      (article89.expected .negated .negated .established).fine = none ∧
      (article89.expected .negated .negated .established).firstTrigger =
        .negated ∧
      (article89.expected .established .undetermined .undetermined).fine =
        some ⟨10000000, 50000000⟩ ∧
      (article89.expected .established .undetermined .undetermined).secondTrigger =
        .undetermined := by
  decide
theorem article89_fine_characterization (refuseInspection obstruct refuseCorrection : FactStatus)
    (range : FineRange) :
    (article89.expected refuseInspection obstruct
        refuseCorrection).fine = some range ↔
      (refuseInspection = .established ∨ obstruct = .established) ∧
        range = ⟨10000000, 50000000⟩ := by
  change gatedFine (refuseInspection.or obstruct) 10000000
        50000000 = some range ↔ _
  rw [gatedFine_eq_some_iff]
  simp [factStatus_or_established_iff]
theorem article89_triggers_iff (refuseInspection obstruct refuseCorrection : FactStatus) :
    (article89.expected refuseInspection obstruct
        refuseCorrection).firstTrigger = .established ∧
      (article89.expected refuseInspection obstruct
        refuseCorrection).secondTrigger = .established ↔
      (refuseInspection = .established ∨ obstruct = .established) ∧
        refuseCorrection = .established := by
  change (refuseInspection.or obstruct) = .established ∧
      ((refuseInspection.or obstruct).and refuseCorrection) =
        .established ↔ _
  simp [factStatus_or_established_iff, factStatus_and_established_iff]
theorem article89_correction_eq (refuseInspection obstruct
    refuseCorrection : FactStatus) :
    (article89.expected refuseInspection obstruct
        refuseCorrection).firstTrigger =
      refuseInspection.or obstruct := rfl
theorem article89_triggers_negated_undetermined_iff
    (refuseInspection obstruct refuseCorrection : FactStatus) :
    ((article89.expected refuseInspection obstruct
        refuseCorrection).firstTrigger = .negated ↔
      refuseInspection = .negated ∧ obstruct = .negated) ∧
    ((article89.expected refuseInspection obstruct
        refuseCorrection).firstTrigger = .undetermined ↔
      (refuseInspection = .undetermined ∨
        obstruct = .undetermined) ∧
        refuseInspection ≠ .established ∧
        obstruct ≠ .established) ∧
    ((article89.expected refuseInspection obstruct
        refuseCorrection).secondTrigger = .negated ↔
      (refuseInspection = .negated ∧ obstruct = .negated) ∨
        refuseCorrection = .negated) ∧
    ((article89.expected refuseInspection obstruct
        refuseCorrection).secondTrigger = .undetermined ↔
      (((refuseInspection = .undetermined ∨
            obstruct = .undetermined) ∧
          refuseInspection ≠ .established ∧
          obstruct ≠ .established) ∨
        refuseCorrection = .undetermined) ∧
        ¬(refuseInspection = .negated ∧ obstruct = .negated) ∧
        refuseCorrection ≠ .negated) := by
  cases refuseInspection <;> cases obstruct <;>
    cases refuseCorrection <;> decide

end CnLaw.Semantics.Administrative.NuclearSafety.PenaltyTriggers
