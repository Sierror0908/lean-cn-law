import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国特种设备安全法》第74、75、76、77、78、79条、
# 第81条第2款、第3款、第85条第2款、第88条、第93条第2款、
# 第95、96条、第97条第2款 · 罚款档次与处罚触发

2013年6月29日通过，2014-01-01施行（版本键2014-01-01，
与既有 SpecialEquipment 模块一致），全法共101条。
原文逐字核对仓库固定镜像的逐条规范层
（CnLawNational.N.Social.S022）。

本专题只核十三条：第74条未经许可从事生产活动的
罚款与没收违法所得、恢复原状或者重新安装改造修理
触发；第75条设计文件未经鉴定擅自用于制造的罚款；
第76、77、78、79条逾期未改正后的罚款（第79条含
吊销生产许可证触发）；第81条第2款生产销售交付
国家明令淘汰设备、第3款涂改倒卖出租出借生产
许可证的罚款与吊销触发；第85条第2款未经许可
擅自充装的罚款；第88条未经许可擅自从事电梯
维护保养的罚款与维护保养单位未按要求维保的
转致处罚触发；第93条第2款检验检测人员同时在
两个以上机构执业的罚款与吊销资格触发；第95条
拒不接受监督检查逾期未改正的罚款、擅自动用调换
转移损毁被查封扣押设备或者主要部件的罚款与
吊销注销触发；第96条吊销许可证后三年内不予
受理新许可申请触发；第97条第2款财产不足以
同时支付时民事赔偿优先触发。

既有登记第21、27、30、31、33、38、40、42、47、48、
69、72、82条不重证，故本专题不含该十三条。
第80条、第81条第1款、第83、84条、第85条第1款、
第86、87条、第89、90、91条、第93条第1款、第94条
镜像规范层引文止于冒号、列举项原文未逐项给出，
收窄不建模，待镜像补齐后另行建模；第92条吊销
资格、第97条第1款民事责任、第98条刑事责任
不在本专题内。

金额约定：罚款区间界限以整数分计，档次含本数。
责令改正或者限期改正、责令停止生产销售使用、
没收违法制造经营的特种设备与违法所得（第74条
没收违法所得触发除外）、予以取缔、停产停业整顿
不在本专题结论内；吊销许可证或者资格、注销使用
登记证书、转致处罚、不予受理新许可申请、民事
赔偿优先只核触发结论。逾期未改正、情节严重
未定时，凡罚款或者触发随之变化的结论无结果
或者保留未定，不把未定当作已改正或者不严重；
并列行为与并列主体逐项独立入参，已确立分支
不被其他分支未定污染。区间无结果只表示本款
罚款触发未成立或者尚不能确定，不编码为零罚款。
-/

namespace CnLaw.Semantics.SpecialEquipment.PenaltyTiers
open CnLaw CnLaw.Organization

/-- 罚款区间：下限与上限，均以整数分计，含本数。 -/
@[legal_model] structure FineRange where
  floor : Nat
  ceiling : Nat
  deriving DecidableEq, Repr

/-- 罚款区间与附加后果（吊销、注销等）触发结论。 -/
@[legal_model] structure FineTriggerResult where
  fine : Option FineRange
  additionalConsequence : FactStatus
  deriving DecidableEq, Repr

/-- 第74条罚款区间与没收违法所得、恢复原状或者重新安装改造修理两项触发结论。 -/
@[legal_model] structure Article74Result where
  fine : Option FineRange
  confiscationTrigger : FactStatus
  restorationTrigger : FactStatus
  deriving DecidableEq, Repr

@[legal_auxiliary "三值析取确证条件，供并列行为与并列主体独立入参的刻画证明"]
theorem factStatus_or_established_iff (a b : FactStatus) :
    (a.or b) = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.or]

@[legal_auxiliary "三值合取确证条件，供逾期未改正与情节严重门控的刻画证明"]
theorem factStatus_and_established_iff (a b : FactStatus) :
    (a.and b) = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.and]

@[legal_auxiliary "三值析取否定条件，供并列行为附加后果否定等价的刻画证明"]
theorem factStatus_or_negated_iff (a b : FactStatus) :
    (a.or b) = .negated ↔ a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> simp [FactStatus.or]

@[legal_auxiliary "三值合取否定条件，供情节严重门控附加后果否定等价的刻画证明"]
theorem factStatus_and_negated_iff (a b : FactStatus) :
    (a.and b) = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> simp [FactStatus.and]

@[legal_auxiliary "三值合取未定条件，供情节严重门控附加后果未定等价的刻画证明"]
theorem factStatus_and_undetermined_iff (a b : FactStatus) :
    (a.and b) = .undetermined ↔
      ¬ (a = .established ∧ b = .established) ∧
        ¬ (a = .negated ∨ b = .negated) := by
  cases a <;> cases b <;> simp [FactStatus.and]

@[legal_model] def article74 :
    LegalModel (FactStatus → FactStatus → FactStatus → Article74Result) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 74 "1"
        "违反本法规定，未经许可从事特种设备生产活动的，责令停止生产，没收违法制造的特种设备，处十万元以上五十万元以下罚款；有违法所得的，没收违法所得；已经实施安装、改造、修理的，责令恢复原状或者责令限期由取得许可的单位重新安装、改造、修理。"
     methods := [.literal]
     conclusion := "未经许可从事特种设备生产活动的，处十万元以上五十万元以下罚款；有违法所得的触发没收违法所得，已经实施安装、改造、修理的触发责令恢复原状或者责令限期由取得许可的单位重新安装、改造、修理。"
     scopeNote := "只核第74条罚款区间与没收违法所得、恢复原状或者重新安装改造修理两项触发；责令停止生产、没收违法制造的特种设备不在本结论内；有违法所得与已经实施安装改造修理逐项独立入参，互不污染。"
     externalFacts := ["是否违反本法规定，未经许可从事特种设备生产活动",
       "是否有违法所得",
       "是否已经实施安装、改造、修理"] },
   fun conduct gains installed => ⟨match conduct with | .established => some ⟨10000000, 50000000⟩ | _ => none, (conduct).and gains, (conduct).and installed⟩⟩
theorem article74_established :
    (article74.expected .established .established .established).fine = some ⟨10000000, 50000000⟩ ∧
      (10000000 : Nat) ≤ 50000000 :=
  by
  decide
theorem article74_gates :
    (article74.expected .negated .established .established).fine = none ∧
      (article74.expected .undetermined .established .established).fine = none :=
  by
  decide
theorem article74_fine_characterization (conduct : FactStatus) (gains : FactStatus) (installed : FactStatus) (range : FineRange) :
    (article74.expected conduct gains installed).fine = some range ↔
      (conduct = .established) ∧ range = ⟨10000000, 50000000⟩ :=
  by
  cases conduct <;> cases gains <;> cases installed <;> simp [article74, eq_comm]
theorem article74_confiscation_iff (conduct : FactStatus) (gains : FactStatus) (installed : FactStatus) :
    (article74.expected conduct gains installed).confiscationTrigger = .established ↔
      (conduct = .established) ∧ gains = .established :=
  by
  cases conduct <;> cases gains <;> cases installed <;> simp [article74, FactStatus.and, eq_comm]
theorem article74_restoration_iff (conduct : FactStatus) (gains : FactStatus) (installed : FactStatus) :
    (article74.expected conduct gains installed).restorationTrigger = .established ↔
      (conduct = .established) ∧ installed = .established :=
  by
  cases conduct <;> cases gains <;> cases installed <;> simp [article74, FactStatus.and, eq_comm]
theorem article74_confiscation_negated_iff (conduct : FactStatus) (gains : FactStatus) (installed : FactStatus) :
    (article74.expected conduct gains installed).confiscationTrigger = .negated ↔
      conduct = .negated ∨ gains = .negated :=
  by
  cases conduct <;> cases gains <;> cases installed <;> simp [article74, FactStatus.and, eq_comm]
theorem article74_confiscation_undetermined_iff (conduct : FactStatus) (gains : FactStatus) (installed : FactStatus) :
    (article74.expected conduct gains installed).confiscationTrigger = .undetermined ↔
      ¬ (conduct = .established ∧ gains = .established) ∧
        ¬ (conduct = .negated ∨ gains = .negated) :=
  by
  cases conduct <;> cases gains <;> cases installed <;> simp [article74, FactStatus.and, eq_comm]
theorem article74_restoration_negated_iff (conduct : FactStatus) (gains : FactStatus) (installed : FactStatus) :
    (article74.expected conduct gains installed).restorationTrigger = .negated ↔
      conduct = .negated ∨ installed = .negated :=
  by
  cases conduct <;> cases gains <;> cases installed <;> simp [article74, FactStatus.and, eq_comm]
theorem article74_restoration_undetermined_iff (conduct : FactStatus) (gains : FactStatus) (installed : FactStatus) :
    (article74.expected conduct gains installed).restorationTrigger = .undetermined ↔
      ¬ (conduct = .established ∧ installed = .established) ∧
        ¬ (conduct = .negated ∨ installed = .negated) :=
  by
  cases conduct <;> cases gains <;> cases installed <;> simp [article74, FactStatus.and, eq_comm]
theorem article74_review_counterexamples :
    article74.expected .established .undetermined .negated =
        ⟨some ⟨10000000, 50000000⟩, .undetermined, .negated⟩ ∧
      article74.expected .established .negated .undetermined =
        ⟨some ⟨10000000, 50000000⟩, .negated, .undetermined⟩ ∧
      article74.expected .negated .established .established =
        ⟨none, .negated, .negated⟩ ∧
      article74.expected .undetermined .established .established =
        ⟨none, .undetermined, .undetermined⟩ :=
  by
  decide
@[legal_model] def article75 :
    LegalModel (FactStatus → Option FineRange) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 75 "1"
        "违反本法规定，特种设备的设计文件未经鉴定，擅自用于制造的，责令改正，没收违法制造的特种设备，处五万元以上五十万元以下罚款。"
     methods := [.literal]
     conclusion := "特种设备的设计文件未经鉴定，擅自用于制造的，处五万元以上五十万元以下罚款。"
     scopeNote := "只核第75条罚款区间；责令改正、没收违法制造的特种设备不在本结论内。"
     externalFacts := ["是否违反本法规定，特种设备的设计文件未经鉴定，擅自用于制造"] },
   fun conduct => match conduct with | .established => some ⟨5000000, 50000000⟩ | _ => none⟩
theorem article75_established :
    (article75.expected .established) = some ⟨5000000, 50000000⟩ ∧
      (5000000 : Nat) ≤ 50000000 :=
  by
  decide
theorem article75_gates :
    (article75.expected .negated) = none ∧
      (article75.expected .undetermined) = none :=
  by
  decide
theorem article75_fine_characterization (conduct : FactStatus) (range : FineRange) :
    (article75.expected conduct) = some range ↔
      (conduct = .established) ∧ range = ⟨5000000, 50000000⟩ :=
  by
  cases conduct <;> simp [article75, eq_comm]
theorem article75_fine_bounds (conduct : FactStatus) (range : FineRange) :
    article75.expected conduct = some range →
      range.floor = 5000000 ∧ range.ceiling = 50000000 ∧ range.floor ≤ range.ceiling :=
  by
  intro h
  rw [article75_fine_characterization] at h
  obtain ⟨-, rfl⟩ := h
  exact ⟨rfl, rfl, by decide⟩
@[legal_model] def article76 :
    LegalModel (FactStatus → FactStatus → Option FineRange) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 76 "1"
        "违反本法规定，未进行型式试验的，责令限期改正；逾期未改正的，处三万元以上三十万元以下罚款。"
     methods := [.literal]
     conclusion := "未进行型式试验，责令限期改正后逾期未改正的，处三万元以上三十万元以下罚款。"
     scopeNote := "只核第76条逾期未改正后的罚款区间；责令限期改正本身不在本结论内，逾期未改正以责令限期改正为前提由外部事实给出，未逾期或者逾期未定时罚款无结果，不编码为零。"
     externalFacts := ["是否违反本法规定，未进行型式试验",
       "责令限期改正后是否逾期未改正"] },
   fun conduct overdue => match (conduct.and overdue) with | .established => some ⟨3000000, 30000000⟩ | _ => none⟩
theorem article76_established :
    (article76.expected .established .established) = some ⟨3000000, 30000000⟩ ∧
      (3000000 : Nat) ≤ 30000000 :=
  by
  decide
theorem article76_gates :
    (article76.expected .negated .established) = none ∧
      (article76.expected .undetermined .established) = none :=
  by
  decide
theorem article76_fine_characterization (conduct : FactStatus) (overdue : FactStatus) (range : FineRange) :
    (article76.expected conduct overdue) = some range ↔
      (conduct = .established) ∧ overdue = .established ∧ range = ⟨3000000, 30000000⟩ :=
  by
  cases conduct <;> cases overdue <;> simp [article76, FactStatus.and, eq_comm]
theorem article76_fine_bounds (conduct : FactStatus) (overdue : FactStatus) (range : FineRange) :
    article76.expected conduct overdue = some range →
      range.floor = 3000000 ∧ range.ceiling = 30000000 ∧ range.floor ≤ range.ceiling :=
  by
  intro h
  rw [article76_fine_characterization] at h
  obtain ⟨- , -, rfl⟩ := h
  exact ⟨rfl, rfl, by decide⟩
@[legal_model] def article77 :
    LegalModel (FactStatus → FactStatus → Option FineRange) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 77 "1"
        "违反本法规定，特种设备出厂时，未按照安全技术规范的要求随附相关技术资料和文件的，责令限期改正；逾期未改正的，责令停止制造、销售，处二万元以上二十万元以下罚款；有违法所得的，没收违法所得。"
     methods := [.literal]
     conclusion := "特种设备出厂时未按照安全技术规范的要求随附相关技术资料和文件，责令限期改正后逾期未改正的，处二万元以上二十万元以下罚款。"
     scopeNote := "只核第77条逾期未改正后的罚款区间；责令限期改正、责令停止制造销售、没收违法所得不在本结论内。"
     externalFacts := ["是否违反本法规定，特种设备出厂时未按照安全技术规范的要求随附相关技术资料和文件",
       "责令限期改正后是否逾期未改正"] },
   fun conduct overdue => match (conduct.and overdue) with | .established => some ⟨2000000, 20000000⟩ | _ => none⟩
theorem article77_established :
    (article77.expected .established .established) = some ⟨2000000, 20000000⟩ ∧
      (2000000 : Nat) ≤ 20000000 :=
  by
  decide
theorem article77_gates :
    (article77.expected .negated .established) = none ∧
      (article77.expected .undetermined .established) = none :=
  by
  decide
theorem article77_fine_characterization (conduct : FactStatus) (overdue : FactStatus) (range : FineRange) :
    (article77.expected conduct overdue) = some range ↔
      (conduct = .established) ∧ overdue = .established ∧ range = ⟨2000000, 20000000⟩ :=
  by
  cases conduct <;> cases overdue <;> simp [article77, FactStatus.and, eq_comm]
theorem article77_fine_bounds (conduct : FactStatus) (overdue : FactStatus) (range : FineRange) :
    article77.expected conduct overdue = some range →
      range.floor = 2000000 ∧ range.ceiling = 20000000 ∧ range.floor ≤ range.ceiling :=
  by
  intro h
  rw [article77_fine_characterization] at h
  obtain ⟨- , -, rfl⟩ := h
  exact ⟨rfl, rfl, by decide⟩
@[legal_model] def article78 :
    LegalModel (FactStatus → FactStatus → FactStatus → Option FineRange) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 78 "1"
        "违反本法规定，特种设备安装、改造、修理的施工单位在施工前未书面告知负责特种设备安全监督管理的部门即行施工的，或者在验收后三十日内未将相关技术资料和文件移交特种设备使用单位的，责令限期改正；逾期未改正的，处一万元以上十万元以下罚款。"
     methods := [.literal]
     conclusion := "施工单位施工前未书面告知即行施工，或者验收后三十日内未移交相关技术资料和文件，责令限期改正后逾期未改正的，处一万元以上十万元以下罚款。"
     scopeNote := "只核第78条逾期未改正后的罚款区间；两类行为逐项独立入参，任一确立即可，三十日期限的起算与届满由外部事实给出；责令限期改正本身不在本结论内。"
     externalFacts := ["特种设备安装、改造、修理的施工单位是否在施工前未书面告知负责特种设备安全监督管理的部门即行施工",
       "特种设备安装、改造、修理的施工单位是否在验收后三十日内未将相关技术资料和文件移交特种设备使用单位",
       "责令限期改正后是否逾期未改正"] },
   fun conduct1 conduct2 overdue => match ((conduct1.or conduct2).and overdue) with | .established => some ⟨1000000, 10000000⟩ | _ => none⟩
theorem article78_established :
    (article78.expected .established .established .established) = some ⟨1000000, 10000000⟩ ∧
      (1000000 : Nat) ≤ 10000000 :=
  by
  decide
theorem article78_gates :
    (article78.expected .negated .established .established) = some ⟨1000000, 10000000⟩ ∧
      (article78.expected .undetermined .established .established) = some ⟨1000000, 10000000⟩ :=
  by
  decide
theorem article78_fine_characterization (conduct1 : FactStatus) (conduct2 : FactStatus) (overdue : FactStatus) (range : FineRange) :
    (article78.expected conduct1 conduct2 overdue) = some range ↔
      (conduct1 = .established ∨ conduct2 = .established) ∧ overdue = .established ∧ range = ⟨1000000, 10000000⟩ :=
  by
  cases conduct1 <;> cases conduct2 <;> cases overdue <;> simp [article78, FactStatus.and, FactStatus.or, eq_comm]
theorem article78_fine_bounds (conduct1 : FactStatus) (conduct2 : FactStatus) (overdue : FactStatus) (range : FineRange) :
    article78.expected conduct1 conduct2 overdue = some range →
      range.floor = 1000000 ∧ range.ceiling = 10000000 ∧ range.floor ≤ range.ceiling :=
  by
  intro h
  rw [article78_fine_characterization] at h
  obtain ⟨- , -, rfl⟩ := h
  exact ⟨rfl, rfl, by decide⟩
@[legal_model] def article79 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 79 "1"
        "违反本法规定，特种设备的制造、安装、改造、重大修理以及锅炉清洗过程，未经监督检验的，责令限期改正；逾期未改正的，处五万元以上二十万元以下罚款；有违法所得的，没收违法所得；情节严重的，吊销生产许可证。"
     methods := [.literal]
     conclusion := "特种设备的制造、安装、改造、重大修理以及锅炉清洗过程未经监督检验，责令限期改正后逾期未改正的，处五万元以上二十万元以下罚款；情节严重的触发吊销生产许可证。"
     scopeNote := "只核第79条逾期未改正后的罚款区间与吊销生产许可证触发；五类过程逐项独立入参；责令限期改正、没收违法所得不在本结论内；吊销触发以逾期未改正为前提建模，情节严重与逾期未改正的衔接关系待法学复核。"
     externalFacts := ["特种设备的制造过程是否未经监督检验",
       "特种设备的安装过程是否未经监督检验",
       "特种设备的改造过程是否未经监督检验",
       "特种设备的重大修理过程是否未经监督检验",
       "锅炉清洗过程是否未经监督检验",
       "责令限期改正后是否逾期未改正",
       "是否情节严重"] },
   fun manufacture installation alteration majorRepair boilerCleaning overdue serious => ⟨match (((((manufacture.or installation).or alteration).or majorRepair).or boilerCleaning).and overdue) with | .established => some ⟨5000000, 20000000⟩ | _ => none, ((((((manufacture.or installation).or alteration).or majorRepair).or boilerCleaning).and overdue)).and serious⟩⟩
theorem article79_established :
    (article79.expected .established .established .established .established .established .established .established).fine = some ⟨5000000, 20000000⟩ ∧
      (5000000 : Nat) ≤ 20000000 :=
  by
  decide
theorem article79_gates :
    (article79.expected .negated .established .established .established .established .established .established).fine = some ⟨5000000, 20000000⟩ ∧
      (article79.expected .undetermined .established .established .established .established .established .established).fine = some ⟨5000000, 20000000⟩ :=
  by
  decide
theorem article79_fine_characterization (manufacture : FactStatus) (installation : FactStatus) (alteration : FactStatus) (majorRepair : FactStatus) (boilerCleaning : FactStatus) (overdue : FactStatus) (serious : FactStatus) (range : FineRange) :
    (article79.expected manufacture installation alteration majorRepair boilerCleaning overdue serious).fine = some range ↔
      (((((manufacture = .established ∨ installation = .established) ∨ alteration = .established) ∨ majorRepair = .established) ∨ boilerCleaning = .established) ∧ overdue = .established) ∧ range = ⟨5000000, 20000000⟩ :=
  by
  by_cases h : (((((manufacture.or installation).or alteration).or majorRepair).or boilerCleaning).and overdue) = .established
  · have hcond := h
    simp only [factStatus_or_established_iff, factStatus_and_established_iff] at hcond
    simp only [article79, h]
    simp [hcond, eq_comm]
  · have hcond := h
    simp only [factStatus_or_established_iff, factStatus_and_established_iff] at hcond
    cases hg : (((((manufacture.or installation).or alteration).or majorRepair).or boilerCleaning).and overdue)
    · exact absurd hg h
    · simp [article79, hg, hcond]
    · simp [article79, hg, hcond]
theorem article79_additional_iff (manufacture : FactStatus) (installation : FactStatus) (alteration : FactStatus) (majorRepair : FactStatus) (boilerCleaning : FactStatus) (overdue : FactStatus) (serious : FactStatus) :
    (article79.expected manufacture installation alteration majorRepair boilerCleaning overdue serious).additionalConsequence = .established ↔
      (((((manufacture = .established ∨ installation = .established) ∨ alteration = .established) ∨ majorRepair = .established) ∨ boilerCleaning = .established) ∧ overdue = .established) ∧ serious = .established :=
  by
  simp [article79, factStatus_or_established_iff, factStatus_and_established_iff]
theorem article79_additional_negated_iff (manufacture : FactStatus) (installation : FactStatus) (alteration : FactStatus) (majorRepair : FactStatus) (boilerCleaning : FactStatus) (overdue : FactStatus) (serious : FactStatus) :
    (article79.expected manufacture installation alteration majorRepair boilerCleaning overdue serious).additionalConsequence = .negated ↔
      ((((manufacture = .negated ∧ installation = .negated) ∧ alteration = .negated) ∧
          majorRepair = .negated) ∧ boilerCleaning = .negated ∨
        overdue = .negated) ∨ serious = .negated :=
  by
  simp [article79, factStatus_or_negated_iff, factStatus_and_negated_iff]
theorem article79_additional_undetermined_iff (manufacture : FactStatus) (installation : FactStatus) (alteration : FactStatus) (majorRepair : FactStatus) (boilerCleaning : FactStatus) (overdue : FactStatus) (serious : FactStatus) :
    (article79.expected manufacture installation alteration majorRepair boilerCleaning overdue serious).additionalConsequence = .undetermined ↔
      ¬ ((((((manufacture = .established ∨ installation = .established) ∨
            alteration = .established) ∨ majorRepair = .established) ∨
          boilerCleaning = .established) ∧ overdue = .established) ∧
        serious = .established) ∧
        ¬ (((((manufacture = .negated ∧ installation = .negated) ∧
            alteration = .negated) ∧ majorRepair = .negated) ∧
          boilerCleaning = .negated ∨ overdue = .negated) ∨
          serious = .negated) :=
  by
  simp [article79, factStatus_and_undetermined_iff, factStatus_and_established_iff,
    factStatus_or_established_iff, factStatus_and_negated_iff, factStatus_or_negated_iff]
theorem article79_review_counterexamples :
    article79.expected .negated .negated .negated .negated .established .established .undetermined =
        ⟨some ⟨5000000, 20000000⟩, .undetermined⟩ ∧
      article79.expected .negated .negated .negated .negated .established .established .negated =
        ⟨some ⟨5000000, 20000000⟩, .negated⟩ ∧
      article79.expected .negated .negated .negated .negated .established .established .established =
        ⟨some ⟨5000000, 20000000⟩, .established⟩ ∧
      article79.expected .negated .negated .negated .negated .negated .established .established =
        ⟨none, .negated⟩ ∧
      article79.expected .negated .negated .negated .negated .established .undetermined .established =
        ⟨none, .undetermined⟩ :=
  by
  decide
@[legal_model] def article81Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → Option FineRange) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 81 "2"
        "违反本法规定，特种设备生产单位生产、销售、交付国家明令淘汰的特种设备的，责令停止生产、销售，没收违法生产、销售、交付的特种设备，处三万元以上三十万元以下罚款；有违法所得的，没收违法所得。"
     methods := [.literal]
     conclusion := "特种设备生产单位生产、销售、交付国家明令淘汰的特种设备的，处三万元以上三十万元以下罚款。"
     scopeNote := "只核第81条第2款罚款区间；生产、销售、交付逐项独立入参；责令停止生产销售、没收违法生产销售交付的特种设备与违法所得不在本结论内。"
     externalFacts := ["特种设备生产单位是否生产国家明令淘汰的特种设备",
       "特种设备生产单位是否销售国家明令淘汰的特种设备",
       "特种设备生产单位是否交付国家明令淘汰的特种设备"] },
   fun produce sell deliver => match ((produce.or sell).or deliver) with | .established => some ⟨3000000, 30000000⟩ | _ => none⟩
theorem article81Paragraph2_established :
    (article81Paragraph2.expected .established .established .established) = some ⟨3000000, 30000000⟩ ∧
      (3000000 : Nat) ≤ 30000000 :=
  by
  decide
theorem article81Paragraph2_gates :
    (article81Paragraph2.expected .negated .established .established) = some ⟨3000000, 30000000⟩ ∧
      (article81Paragraph2.expected .undetermined .established .established) = some ⟨3000000, 30000000⟩ :=
  by
  decide
theorem article81Paragraph2_fine_characterization (produce : FactStatus) (sell : FactStatus) (deliver : FactStatus) (range : FineRange) :
    (article81Paragraph2.expected produce sell deliver) = some range ↔
      (produce = .established ∨ sell = .established ∨ deliver = .established) ∧ range = ⟨3000000, 30000000⟩ :=
  by
  cases produce <;> cases sell <;> cases deliver <;> simp [article81Paragraph2, FactStatus.or, eq_comm]
theorem article81Paragraph2_fine_bounds (produce : FactStatus) (sell : FactStatus) (deliver : FactStatus) (range : FineRange) :
    article81Paragraph2.expected produce sell deliver = some range →
      range.floor = 3000000 ∧ range.ceiling = 30000000 ∧ range.floor ≤ range.ceiling :=
  by
  intro h
  rw [article81Paragraph2_fine_characterization] at h
  obtain ⟨-, rfl⟩ := h
  exact ⟨rfl, rfl, by decide⟩
@[legal_model] def article81Paragraph3 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 81 "3"
        "特种设备生产单位涂改、倒卖、出租、出借生产许可证的，责令停止生产，处五万元以上五十万元以下罚款；情节严重的，吊销生产许可证。"
     methods := [.literal]
     conclusion := "特种设备生产单位涂改、倒卖、出租、出借生产许可证的，处五万元以上五十万元以下罚款；情节严重的触发吊销生产许可证。"
     scopeNote := "只核第81条第3款罚款区间与吊销生产许可证触发；涂改、倒卖、出租、出借逐项独立入参；责令停止生产不在本结论内。"
     externalFacts := ["特种设备生产单位是否涂改生产许可证",
       "特种设备生产单位是否倒卖生产许可证",
       "特种设备生产单位是否出租生产许可证",
       "特种设备生产单位是否出借生产许可证",
       "是否情节严重"] },
   fun alter resell rent lend serious => ⟨match (((alter.or resell).or rent).or lend) with | .established => some ⟨5000000, 50000000⟩ | _ => none, ((((alter.or resell).or rent).or lend)).and serious⟩⟩
theorem article81Paragraph3_established :
    (article81Paragraph3.expected .established .established .established .established .established).fine = some ⟨5000000, 50000000⟩ ∧
      (5000000 : Nat) ≤ 50000000 :=
  by
  decide
theorem article81Paragraph3_gates :
    (article81Paragraph3.expected .negated .established .established .established .established).fine = some ⟨5000000, 50000000⟩ ∧
      (article81Paragraph3.expected .undetermined .established .established .established .established).fine = some ⟨5000000, 50000000⟩ :=
  by
  decide
theorem article81Paragraph3_fine_characterization (alter : FactStatus) (resell : FactStatus) (rent : FactStatus) (lend : FactStatus) (serious : FactStatus) (range : FineRange) :
    (article81Paragraph3.expected alter resell rent lend serious).fine = some range ↔
      (alter = .established ∨ resell = .established ∨ rent = .established ∨ lend = .established) ∧ range = ⟨5000000, 50000000⟩ :=
  by
  cases alter <;> cases resell <;> cases rent <;> cases lend <;> cases serious <;> simp [article81Paragraph3, FactStatus.or, eq_comm]
theorem article81Paragraph3_additional_iff (alter : FactStatus) (resell : FactStatus) (rent : FactStatus) (lend : FactStatus) (serious : FactStatus) :
    (article81Paragraph3.expected alter resell rent lend serious).additionalConsequence = .established ↔
      (alter = .established ∨ resell = .established ∨ rent = .established ∨ lend = .established) ∧ serious = .established :=
  by
  cases alter <;> cases resell <;> cases rent <;> cases lend <;> cases serious <;> simp [article81Paragraph3, FactStatus.and, FactStatus.or, eq_comm]
theorem article81Paragraph3_additional_negated_iff (alter : FactStatus) (resell : FactStatus) (rent : FactStatus) (lend : FactStatus) (serious : FactStatus) :
    (article81Paragraph3.expected alter resell rent lend serious).additionalConsequence = .negated ↔
      (alter = .negated ∧ resell = .negated ∧ rent = .negated ∧ lend = .negated) ∨
        serious = .negated :=
  by
  cases alter <;> cases resell <;> cases rent <;> cases lend <;> cases serious <;> simp [article81Paragraph3, FactStatus.and, FactStatus.or, eq_comm]
theorem article81Paragraph3_additional_undetermined_iff (alter : FactStatus) (resell : FactStatus) (rent : FactStatus) (lend : FactStatus) (serious : FactStatus) :
    (article81Paragraph3.expected alter resell rent lend serious).additionalConsequence = .undetermined ↔
      ¬ ((alter = .established ∨ resell = .established ∨ rent = .established ∨
          lend = .established) ∧ serious = .established) ∧
        ¬ ((alter = .negated ∧ resell = .negated ∧ rent = .negated ∧
          lend = .negated) ∨ serious = .negated) :=
  by
  cases alter <;> cases resell <;> cases rent <;> cases lend <;> cases serious <;> simp [article81Paragraph3, FactStatus.and, FactStatus.or, eq_comm]
theorem article81Paragraph3_review_counterexamples :
    article81Paragraph3.expected .negated .negated .negated .established .undetermined =
        ⟨some ⟨5000000, 50000000⟩, .undetermined⟩ ∧
      article81Paragraph3.expected .negated .negated .negated .established .negated =
        ⟨some ⟨5000000, 50000000⟩, .negated⟩ ∧
      article81Paragraph3.expected .negated .negated .negated .established .established =
        ⟨some ⟨5000000, 50000000⟩, .established⟩ ∧
      article81Paragraph3.expected .negated .negated .negated .negated .established =
        ⟨none, .negated⟩ :=
  by
  decide
@[legal_model] def article85Paragraph2 :
    LegalModel (FactStatus → FactStatus → Option FineRange) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 85 "2"
        "违反本法规定，未经许可，擅自从事移动式压力容器或者气瓶充装活动的，予以取缔，没收违法充装的气瓶，处十万元以上五十万元以下罚款；有违法所得的，没收违法所得。"
     methods := [.literal]
     conclusion := "未经许可擅自从事移动式压力容器或者气瓶充装活动的，处十万元以上五十万元以下罚款。"
     scopeNote := "只核第85条第2款罚款区间；移动式压力容器与气瓶两类充装活动逐项独立入参；予以取缔、没收违法充装的气瓶与违法所得不在本结论内。"
     externalFacts := ["是否未经许可，擅自从事移动式压力容器充装活动",
       "是否未经许可，擅自从事气瓶充装活动"] },
   fun vessel cylinder => match (vessel.or cylinder) with | .established => some ⟨10000000, 50000000⟩ | _ => none⟩
theorem article85Paragraph2_established :
    (article85Paragraph2.expected .established .established) = some ⟨10000000, 50000000⟩ ∧
      (10000000 : Nat) ≤ 50000000 :=
  by
  decide
theorem article85Paragraph2_gates :
    (article85Paragraph2.expected .negated .established) = some ⟨10000000, 50000000⟩ ∧
      (article85Paragraph2.expected .undetermined .established) = some ⟨10000000, 50000000⟩ :=
  by
  decide
theorem article85Paragraph2_fine_characterization (vessel : FactStatus) (cylinder : FactStatus) (range : FineRange) :
    (article85Paragraph2.expected vessel cylinder) = some range ↔
      (vessel = .established ∨ cylinder = .established) ∧ range = ⟨10000000, 50000000⟩ :=
  by
  cases vessel <;> cases cylinder <;> simp [article85Paragraph2, FactStatus.or, eq_comm]
theorem article85Paragraph2_fine_bounds (vessel : FactStatus) (cylinder : FactStatus) (range : FineRange) :
    article85Paragraph2.expected vessel cylinder = some range →
      range.floor = 10000000 ∧ range.ceiling = 50000000 ∧ range.floor ≤ range.ceiling :=
  by
  intro h
  rw [article85Paragraph2_fine_characterization] at h
  obtain ⟨-, rfl⟩ := h
  exact ⟨rfl, rfl, by decide⟩
@[legal_model] def article88Paragraph1 :
    LegalModel (FactStatus → Option FineRange) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 88 "1"
        "违反本法规定，未经许可，擅自从事电梯维护保养的，责令停止违法行为，处一万元以上十万元以下罚款；有违法所得的，没收违法所得。"
     methods := [.literal]
     conclusion := "未经许可擅自从事电梯维护保养的，处一万元以上十万元以下罚款。"
     scopeNote := "只核第88条第1款罚款区间；责令停止违法行为、没收违法所得不在本结论内。"
     externalFacts := ["是否未经许可，擅自从事电梯维护保养"] },
   fun conduct => match conduct with | .established => some ⟨1000000, 10000000⟩ | _ => none⟩
theorem article88Paragraph1_established :
    (article88Paragraph1.expected .established) = some ⟨1000000, 10000000⟩ ∧
      (1000000 : Nat) ≤ 10000000 :=
  by
  decide
theorem article88Paragraph1_gates :
    (article88Paragraph1.expected .negated) = none ∧
      (article88Paragraph1.expected .undetermined) = none :=
  by
  decide
theorem article88Paragraph1_fine_characterization (conduct : FactStatus) (range : FineRange) :
    (article88Paragraph1.expected conduct) = some range ↔
      (conduct = .established) ∧ range = ⟨1000000, 10000000⟩ :=
  by
  cases conduct <;> simp [article88Paragraph1, eq_comm]
theorem article88Paragraph1_fine_bounds (conduct : FactStatus) (range : FineRange) :
    article88Paragraph1.expected conduct = some range →
      range.floor = 1000000 ∧ range.ceiling = 10000000 ∧ range.floor ≤ range.ceiling :=
  by
  intro h
  rw [article88Paragraph1_fine_characterization] at h
  obtain ⟨-, rfl⟩ := h
  exact ⟨rfl, rfl, by decide⟩
@[legal_model] def article88Paragraph2 :
    LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 88 "2"
        "电梯的维护保养单位未按照本法规定以及安全技术规范的要求，进行电梯维护保养的，依照前款规定处罚。"
     methods := [.literal]
     conclusion := "电梯的维护保养单位未按照本法规定以及安全技术规范的要求进行电梯维护保养的，触发依照第88条第1款规定处罚。"
     scopeNote := "只核第88条第2款转致处罚触发；具体罚款区间见第88条第1款模型，不在本结论内重复。"
     externalFacts := ["电梯的维护保养单位是否未按照本法规定以及安全技术规范的要求进行电梯维护保养"] },
   fun conduct => conduct⟩
theorem article88Paragraph2_established :
    article88Paragraph2.expected .established = .established :=
  by
  decide
theorem article88Paragraph2_gates :
    article88Paragraph2.expected .negated = .negated ∧
      article88Paragraph2.expected .undetermined = .undetermined :=
  by
  decide
theorem article88Paragraph2_established_iff (conduct : FactStatus) :
    article88Paragraph2.expected conduct = .established ↔ (conduct = .established) :=
  by
  cases conduct <;> simp [article88Paragraph2, eq_comm]
theorem article88Paragraph2_negated_iff (conduct : FactStatus) :
    article88Paragraph2.expected conduct = .negated ↔ conduct = .negated :=
  by
  cases conduct <;> simp [article88Paragraph2, eq_comm]
theorem article88Paragraph2_undetermined_iff (conduct : FactStatus) :
    article88Paragraph2.expected conduct = .undetermined ↔ conduct = .undetermined :=
  by
  cases conduct <;> simp [article88Paragraph2]
@[legal_model] def article93Paragraph2 :
    LegalModel (FactStatus → FactStatus → FineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 93 "2"
        "违反本法规定，特种设备检验、检测机构的检验、检测人员同时在两个以上检验、检测机构中执业的，处五千元以上五万元以下罚款；情节严重的，吊销其资格。"
     methods := [.literal]
     conclusion := "特种设备检验、检测机构的检验、检测人员同时在两个以上检验、检测机构中执业的，处五千元以上五万元以下罚款；情节严重的触发吊销其资格。"
     scopeNote := "只核第93条第2款罚款区间与吊销资格触发；两个以上机构的计数由外部事实给出。"
     externalFacts := ["特种设备检验、检测机构的检验、检测人员是否同时在两个以上检验、检测机构中执业",
       "是否情节严重"] },
   fun conduct serious => ⟨match conduct with | .established => some ⟨500000, 5000000⟩ | _ => none, (conduct).and serious⟩⟩
theorem article93Paragraph2_established :
    (article93Paragraph2.expected .established .established).fine = some ⟨500000, 5000000⟩ ∧
      (500000 : Nat) ≤ 5000000 :=
  by
  decide
theorem article93Paragraph2_gates :
    (article93Paragraph2.expected .negated .established).fine = none ∧
      (article93Paragraph2.expected .undetermined .established).fine = none :=
  by
  decide
theorem article93Paragraph2_fine_characterization (conduct : FactStatus) (serious : FactStatus) (range : FineRange) :
    (article93Paragraph2.expected conduct serious).fine = some range ↔
      (conduct = .established) ∧ range = ⟨500000, 5000000⟩ :=
  by
  cases conduct <;> cases serious <;> simp [article93Paragraph2, eq_comm]
theorem article93Paragraph2_additional_iff (conduct : FactStatus) (serious : FactStatus) :
    (article93Paragraph2.expected conduct serious).additionalConsequence = .established ↔
      (conduct = .established) ∧ serious = .established :=
  by
  cases conduct <;> cases serious <;> simp [article93Paragraph2, FactStatus.and, eq_comm]
theorem article93Paragraph2_additional_negated_iff (conduct : FactStatus) (serious : FactStatus) :
    (article93Paragraph2.expected conduct serious).additionalConsequence = .negated ↔
      conduct = .negated ∨ serious = .negated :=
  by
  cases conduct <;> cases serious <;> simp [article93Paragraph2, FactStatus.and, eq_comm]
theorem article93Paragraph2_additional_undetermined_iff (conduct : FactStatus) (serious : FactStatus) :
    (article93Paragraph2.expected conduct serious).additionalConsequence = .undetermined ↔
      ¬ (conduct = .established ∧ serious = .established) ∧
        ¬ (conduct = .negated ∨ serious = .negated) :=
  by
  cases conduct <;> cases serious <;> simp [article93Paragraph2, FactStatus.and, eq_comm]
theorem article93Paragraph2_review_counterexamples :
    article93Paragraph2.expected .established .undetermined =
        ⟨some ⟨500000, 5000000⟩, .undetermined⟩ ∧
      article93Paragraph2.expected .established .negated =
        ⟨some ⟨500000, 5000000⟩, .negated⟩ ∧
      article93Paragraph2.expected .established .established =
        ⟨some ⟨500000, 5000000⟩, .established⟩ ∧
      article93Paragraph2.expected .negated .established =
        ⟨none, .negated⟩ ∧
      article93Paragraph2.expected .undetermined .established =
        ⟨none, .undetermined⟩ :=
  by
  decide
@[legal_model] def article95Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → Option FineRange) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 95 "1"
        "违反本法规定，特种设备生产、经营、使用单位或者检验、检测机构拒不接受负责特种设备安全监督管理的部门依法实施的监督检查的，责令限期改正；逾期未改正的，责令停产停业整顿，处二万元以上二十万元以下罚款。"
     methods := [.literal]
     conclusion := "特种设备生产、经营、使用单位或者检验、检测机构拒不接受依法实施的监督检查，责令限期改正后逾期未改正的，处二万元以上二十万元以下罚款。"
     scopeNote := "只核第95条第1款逾期未改正后的罚款区间；四类主体逐项独立入参；责令限期改正、责令停产停业整顿不在本结论内。"
     externalFacts := ["特种设备生产单位是否拒不接受负责特种设备安全监督管理的部门依法实施的监督检查",
       "特种设备经营单位是否拒不接受负责特种设备安全监督管理的部门依法实施的监督检查",
       "特种设备使用单位是否拒不接受负责特种设备安全监督管理的部门依法实施的监督检查",
       "特种设备检验、检测机构是否拒不接受负责特种设备安全监督管理的部门依法实施的监督检查",
       "责令限期改正后是否逾期未改正"] },
   fun production operation use inspection overdue => match ((((production.or operation).or use).or inspection).and overdue) with | .established => some ⟨2000000, 20000000⟩ | _ => none⟩
theorem article95Paragraph1_established :
    (article95Paragraph1.expected .established .established .established .established .established) = some ⟨2000000, 20000000⟩ ∧
      (2000000 : Nat) ≤ 20000000 :=
  by
  decide
theorem article95Paragraph1_gates :
    (article95Paragraph1.expected .negated .established .established .established .established) = some ⟨2000000, 20000000⟩ ∧
      (article95Paragraph1.expected .undetermined .established .established .established .established) = some ⟨2000000, 20000000⟩ :=
  by
  decide
theorem article95Paragraph1_fine_characterization (production : FactStatus) (operation : FactStatus) (use : FactStatus) (inspection : FactStatus) (overdue : FactStatus) (range : FineRange) :
    (article95Paragraph1.expected production operation use inspection overdue) = some range ↔
      (production = .established ∨ operation = .established ∨ use = .established ∨ inspection = .established) ∧ overdue = .established ∧ range = ⟨2000000, 20000000⟩ :=
  by
  cases production <;> cases operation <;> cases use <;> cases inspection <;> cases overdue <;> simp [article95Paragraph1, FactStatus.and, FactStatus.or, eq_comm]
theorem article95Paragraph1_fine_bounds (production : FactStatus) (operation : FactStatus) (use : FactStatus) (inspection : FactStatus) (overdue : FactStatus) (range : FineRange) :
    article95Paragraph1.expected production operation use inspection overdue = some range →
      range.floor = 2000000 ∧ range.ceiling = 20000000 ∧ range.floor ≤ range.ceiling :=
  by
  intro h
  rw [article95Paragraph1_fine_characterization] at h
  obtain ⟨- , -, rfl⟩ := h
  exact ⟨rfl, rfl, by decide⟩
@[legal_model] def article95Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 95 "2"
        "特种设备生产、经营、使用单位擅自动用、调换、转移、损毁被查封、扣押的特种设备或者其主要部件的，责令改正，处五万元以上二十万元以下罚款；情节严重的，吊销生产许可证，注销特种设备使用登记证书。"
     methods := [.literal]
     conclusion := "特种设备生产、经营、使用单位擅自动用、调换、转移、损毁被查封、扣押的特种设备或者其主要部件的，处五万元以上二十万元以下罚款；情节严重的触发吊销生产许可证、注销特种设备使用登记证书。"
     scopeNote := "只核第95条第2款罚款区间与吊销生产许可证、注销使用登记证书触发；动用、调换、转移、损毁逐项独立入参；责令改正不在本结论内；两项附加措施对不同主体的适用分工待法学复核。"
     externalFacts := ["特种设备生产、经营、使用单位是否擅自动用被查封、扣押的特种设备或者其主要部件",
       "特种设备生产、经营、使用单位是否擅自调换被查封、扣押的特种设备或者其主要部件",
       "特种设备生产、经营、使用单位是否擅自转移被查封、扣押的特种设备或者其主要部件",
       "特种设备生产、经营、使用单位是否擅自损毁被查封、扣押的特种设备或者其主要部件",
       "是否情节严重"] },
   fun use swap transfer damage serious => ⟨match (((use.or swap).or transfer).or damage) with | .established => some ⟨5000000, 20000000⟩ | _ => none, ((((use.or swap).or transfer).or damage)).and serious⟩⟩
theorem article95Paragraph2_established :
    (article95Paragraph2.expected .established .established .established .established .established).fine = some ⟨5000000, 20000000⟩ ∧
      (5000000 : Nat) ≤ 20000000 :=
  by
  decide
theorem article95Paragraph2_gates :
    (article95Paragraph2.expected .negated .established .established .established .established).fine = some ⟨5000000, 20000000⟩ ∧
      (article95Paragraph2.expected .undetermined .established .established .established .established).fine = some ⟨5000000, 20000000⟩ :=
  by
  decide
theorem article95Paragraph2_fine_characterization (use : FactStatus) (swap : FactStatus) (transfer : FactStatus) (damage : FactStatus) (serious : FactStatus) (range : FineRange) :
    (article95Paragraph2.expected use swap transfer damage serious).fine = some range ↔
      (use = .established ∨ swap = .established ∨ transfer = .established ∨ damage = .established) ∧ range = ⟨5000000, 20000000⟩ :=
  by
  cases use <;> cases swap <;> cases transfer <;> cases damage <;> cases serious <;> simp [article95Paragraph2, FactStatus.or, eq_comm]
theorem article95Paragraph2_additional_iff (use : FactStatus) (swap : FactStatus) (transfer : FactStatus) (damage : FactStatus) (serious : FactStatus) :
    (article95Paragraph2.expected use swap transfer damage serious).additionalConsequence = .established ↔
      (use = .established ∨ swap = .established ∨ transfer = .established ∨ damage = .established) ∧ serious = .established :=
  by
  cases use <;> cases swap <;> cases transfer <;> cases damage <;> cases serious <;> simp [article95Paragraph2, FactStatus.and, FactStatus.or, eq_comm]
theorem article95Paragraph2_additional_negated_iff (use : FactStatus) (swap : FactStatus) (transfer : FactStatus) (damage : FactStatus) (serious : FactStatus) :
    (article95Paragraph2.expected use swap transfer damage serious).additionalConsequence = .negated ↔
      (use = .negated ∧ swap = .negated ∧ transfer = .negated ∧ damage = .negated) ∨
        serious = .negated :=
  by
  cases use <;> cases swap <;> cases transfer <;> cases damage <;> cases serious <;> simp [article95Paragraph2, FactStatus.and, FactStatus.or, eq_comm]
theorem article95Paragraph2_additional_undetermined_iff (use : FactStatus) (swap : FactStatus) (transfer : FactStatus) (damage : FactStatus) (serious : FactStatus) :
    (article95Paragraph2.expected use swap transfer damage serious).additionalConsequence = .undetermined ↔
      ¬ ((use = .established ∨ swap = .established ∨ transfer = .established ∨
          damage = .established) ∧ serious = .established) ∧
        ¬ ((use = .negated ∧ swap = .negated ∧ transfer = .negated ∧
          damage = .negated) ∨ serious = .negated) :=
  by
  cases use <;> cases swap <;> cases transfer <;> cases damage <;> cases serious <;> simp [article95Paragraph2, FactStatus.and, FactStatus.or, eq_comm]
theorem article95Paragraph2_review_counterexamples :
    article95Paragraph2.expected .negated .negated .established .negated .undetermined =
        ⟨some ⟨5000000, 20000000⟩, .undetermined⟩ ∧
      article95Paragraph2.expected .negated .negated .established .negated .negated =
        ⟨some ⟨5000000, 20000000⟩, .negated⟩ ∧
      article95Paragraph2.expected .negated .negated .established .negated .established =
        ⟨some ⟨5000000, 20000000⟩, .established⟩ ∧
      article95Paragraph2.expected .negated .negated .negated .negated .established =
        ⟨none, .negated⟩ :=
  by
  decide
@[legal_model] def article96 :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 96 "1"
        "违反本法规定，被依法吊销许可证的，自吊销许可证之日起三年内，负责特种设备安全监督管理的部门不予受理其新的许可申请。"
     methods := [.literal]
     conclusion := "被依法吊销许可证的，自吊销许可证之日起三年内，触发负责特种设备安全监督管理的部门不予受理其新的许可申请。"
     scopeNote := "只核第96条不予受理新许可申请的触发；三年期间的起算与届满由外部事实给出，本模型不作公历日期计算。"
     externalFacts := ["是否违反本法规定，被依法吊销许可证",
       "是否自吊销许可证之日起三年内提出新的许可申请"] },
   fun revoked withinThreeYears => (revoked.and withinThreeYears)⟩
theorem article96_established :
    article96.expected .established .established = .established :=
  by
  decide
theorem article96_gates :
    article96.expected .negated .established = .negated ∧
      article96.expected .undetermined .established = .undetermined :=
  by
  decide
theorem article96_established_iff (revoked : FactStatus) (withinThreeYears : FactStatus) :
    article96.expected revoked withinThreeYears = .established ↔ (revoked = .established ∧ withinThreeYears = .established) :=
  by
  cases revoked <;> cases withinThreeYears <;> simp [article96, FactStatus.and, eq_comm]
theorem article96_negated_iff (revoked : FactStatus) (withinThreeYears : FactStatus) :
    article96.expected revoked withinThreeYears = .negated ↔ revoked = .negated ∨ withinThreeYears = .negated :=
  by
  cases revoked <;> cases withinThreeYears <;> simp [article96, FactStatus.and, eq_comm]
theorem article96_undetermined_iff (revoked : FactStatus) (withinThreeYears : FactStatus) :
    article96.expected revoked withinThreeYears = .undetermined ↔
      ¬ (revoked = .established ∧ withinThreeYears = .established) ∧
        ¬ (revoked = .negated ∨ withinThreeYears = .negated) :=
  by
  cases revoked <;> cases withinThreeYears <;> simp [article96, FactStatus.and, eq_comm]
@[legal_model] def article97Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 97 "2"
        "违反本法规定，应当承担民事赔偿责任和缴纳罚款、罚金，其财产不足以同时支付时，先承担民事赔偿责任。"
     methods := [.literal]
     conclusion := "应当承担民事赔偿责任和缴纳罚款、罚金，其财产不足以同时支付时，触发先承担民事赔偿责任。"
     scopeNote := "只核第97条第2款民事赔偿优先触发；财产是否不足以同时支付由外部事实给出，具体清偿数额不在本结论内。"
     externalFacts := ["是否违反本法规定，应当承担民事赔偿责任",
       "是否违反本法规定，应当缴纳罚款、罚金",
       "其财产是否不足以同时支付民事赔偿责任与罚款、罚金"] },
   fun civil fineDuty insufficient => ((civil.and fineDuty).and insufficient)⟩
theorem article97Paragraph2_established :
    article97Paragraph2.expected .established .established .established = .established :=
  by
  decide
theorem article97Paragraph2_gates :
    article97Paragraph2.expected .negated .established .established = .negated ∧
      article97Paragraph2.expected .undetermined .established .established = .undetermined :=
  by
  decide
theorem article97Paragraph2_established_iff (civil : FactStatus) (fineDuty : FactStatus) (insufficient : FactStatus) :
    article97Paragraph2.expected civil fineDuty insufficient = .established ↔ (civil = .established ∧ fineDuty = .established ∧ insufficient = .established) :=
  by
  cases civil <;> cases fineDuty <;> cases insufficient <;> simp [article97Paragraph2, FactStatus.and, eq_comm]
theorem article97Paragraph2_negated_iff (civil : FactStatus) (fineDuty : FactStatus) (insufficient : FactStatus) :
    article97Paragraph2.expected civil fineDuty insufficient = .negated ↔ civil = .negated ∨ fineDuty = .negated ∨ insufficient = .negated :=
  by
  cases civil <;> cases fineDuty <;> cases insufficient <;> simp [article97Paragraph2, FactStatus.and, eq_comm]

theorem article97Paragraph2_undetermined_iff (civil : FactStatus) (fineDuty : FactStatus) (insufficient : FactStatus) :
    article97Paragraph2.expected civil fineDuty insufficient = .undetermined ↔
      ¬ (civil = .established ∧ fineDuty = .established ∧
        insufficient = .established) ∧
        ¬ (civil = .negated ∨ fineDuty = .negated ∨ insufficient = .negated) :=
  by
  cases civil <;> cases fineDuty <;> cases insufficient <;> simp [article97Paragraph2, FactStatus.and, eq_comm]

end CnLaw.Semantics.SpecialEquipment.PenaltyTiers
