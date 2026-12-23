import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国出口管制法》第34条、第35条、第36条、第37条、第38条 ·
违法经营额罚款档次与拒绝、阻碍监督检查的罚款

2020-10-17 通过，2020-12-01 施行（第49条）。原文逐字核对仓库固定
镜像的逐条规范层（CnLawNational.N.Economic.S059）。

本专题只核罚款金额档次：第34条与第37条违法经营额五十万元以上
分别并处五倍以上十倍以下、十倍以上二十倍以下罚款，没有违法
经营额或者不足五十万元的并处五十万元以上五百万元以下罚款；
第35条两款分别以二十万元、五万元为界；第36条以十万元为界并处
三倍以上五倍以下或者十万元以上五十万元以下罚款；第38条拒绝、
阻碍监督检查并处十万元以上三十万元以下罚款，情节严重的责令
停业整顿直至吊销资格。第9、10、12、18、19、39条已有既有模块，
第33条已有既有登记，本专题不重证。警告、责令停止违法行为、
没收违法所得、撤销许可等非金额后果不在本专题内。

金额以人民币元精确有理数计。没有违法经营额与违法经营额未核定
严格区分：前者落入固定金额档，后者保留未定、不产生档次；已核定
经营额为负属非法输入，不产生档次；没有违法经营额时金额入参
不参与计算，其取值不影响固定档。恰达门槛金额的落入倍数档，
门槛以下落入固定档，边界逐条以定理锁定。
-/

namespace CnLaw.Semantics.Economic.ExportControl.PenaltyBands
open CnLaw CnLaw.Organization

/-- 罚款档次的通用形状：已核定有违法经营额且达到门槛的，按
经营额倍数区间；没有违法经营额或者经营额不足门槛的，按固定
金额区间；经营额有无未核定的保留未定；已核定经营额为负不
产生档次。没有违法经营额时金额入参不参与计算。 -/
@[legal_auxiliary "罚款档次通用形状，供第34至37条各档实例化"]
def fineBand (threshold lowMultiple highMultiple fixedLow fixedHigh : Rat)
    (hasAmount : FactStatus) (amount : Rat) : Option (Rat × Rat) :=
  match hasAmount with
  | .established =>
      if 0 ≤ amount then
        if threshold ≤ amount then
          some (lowMultiple * amount, highMultiple * amount)
        else
          some (fixedLow, fixedHigh)
      else
        none
  | .negated => some (fixedLow, fixedHigh)
  | .undetermined => none

@[legal_auxiliary "罚款档次通用形状的边界性质，供各条实例化"]
theorem fineBand_at_threshold (threshold lowMultiple highMultiple
    fixedLow fixedHigh : Rat) (h : 0 ≤ threshold) :
    fineBand threshold lowMultiple highMultiple fixedLow fixedHigh
        .established threshold =
      some (lowMultiple * threshold, highMultiple * threshold) := by
  simp [fineBand, h]

@[legal_auxiliary "罚款档次通用形状的边界性质，供各条实例化"]
theorem fineBand_at_or_above_threshold (threshold lowMultiple highMultiple
    fixedLow fixedHigh amount : Rat)
    (hT : 0 ≤ threshold) (h : threshold ≤ amount) :
    fineBand threshold lowMultiple highMultiple fixedLow fixedHigh
        .established amount =
      some (lowMultiple * amount, highMultiple * amount) := by
  simp [fineBand, (by grind : (0:Rat) ≤ amount), h]

@[legal_auxiliary "罚款档次通用形状的边界性质，供各条实例化"]
theorem fineBand_below_threshold (threshold lowMultiple highMultiple
    fixedLow fixedHigh amount : Rat)
    (h0 : 0 ≤ amount) (h : amount < threshold) :
    fineBand threshold lowMultiple highMultiple fixedLow fixedHigh
        .established amount = some (fixedLow, fixedHigh) := by
  simp [fineBand, h0, (by grind : ¬ threshold ≤ amount)]

@[legal_auxiliary "罚款档次通用形状的边界性质，供各条实例化"]
theorem fineBand_no_amount (threshold lowMultiple highMultiple
    fixedLow fixedHigh amount : Rat) :
    fineBand threshold lowMultiple highMultiple fixedLow fixedHigh
        .negated amount = some (fixedLow, fixedHigh) := by
  rfl

@[legal_auxiliary "罚款档次通用形状的边界性质，供各条实例化"]
theorem fineBand_undetermined (threshold lowMultiple highMultiple
    fixedLow fixedHigh amount : Rat) :
    fineBand threshold lowMultiple highMultiple fixedLow fixedHigh
        .undetermined amount = none := by
  rfl

@[legal_auxiliary "罚款档次通用形状的边界性质，供各条实例化"]
theorem fineBand_negative_none (threshold lowMultiple highMultiple
    fixedLow fixedHigh amount : Rat) (h : amount < 0) :
    fineBand threshold lowMultiple highMultiple fixedLow fixedHigh
        .established amount = none := by
  simp [fineBand, (by grind : ¬ (0:Rat) ≤ amount)]

/-- 第34条罚款档次：未经许可擅自出口、超出许可范围出口或者
出口禁止出口的管制物项，违法经营额五十万元以上的并处五倍以上
十倍以下罚款，没有或者不足五十万元的并处五十万元以上五百万元
以下罚款。 -/
@[legal_model] def unlicensedExportFine :
    LegalModel (FactStatus → Rat → Option (Rat × Rat)) :=
  ⟨{ source := ⟨⟨.registered "cn_05_059", "2020-12-01", 34, "1"⟩,
        "出口经营者有下列行为之一的，责令停止违法行为，没收违法所得，违法经营额五十万元以上的，并处违法经营额五倍以上十倍以下罚款；没有违法经营额或者违法经营额不足五十万元的，并处五十万元以上五百万元以下罚款；情节严重的，责令停业整顿，直至吊销相关管制物项出口经营资格："⟩
     methods := [.literal]
     conclusion := "违法经营额五十万元以上的罚款为经营额五倍以上十倍以下，没有或者不足五十万元的为五十万元以上五百万元以下。"
     scopeNote := "下列行为三项的认定、责令停止违法行为、没收违法所得与情节严重后果不在本模型内；经营额有无与数额由外部核定，未核定保留未定。"
     externalFacts := ["是否有违法经营额",
       "违法经营额（人民币元，精确有理数）"] },
   fineBand 500000 5 10 500000 5000000⟩

theorem unlicensedExportFine_at_threshold :
    unlicensedExportFine.expected .established 500000 =
      some (2500000, 5000000) := by
  simp only [unlicensedExportFine]
  rw [fineBand_at_threshold 500000 5 10 500000 5000000 (by grind)]
  grind

theorem unlicensedExportFine_below (amount : Rat)
    (h0 : 0 ≤ amount) (h : amount < 500000) :
    unlicensedExportFine.expected .established amount =
      some (500000, 5000000) :=
  fineBand_below_threshold 500000 5 10 500000 5000000 amount h0 h

theorem unlicensedExportFine_no_amount (amount : Rat) :
    unlicensedExportFine.expected .negated amount =
      some (500000, 5000000) :=
  fineBand_no_amount 500000 5 10 500000 5000000 amount

theorem unlicensedExportFine_undetermined (amount : Rat) :
    unlicensedExportFine.expected .undetermined amount = none :=
  fineBand_undetermined 500000 5 10 500000 5000000 amount

theorem unlicensedExportFine_at_or_above (amount : Rat) (h : 500000 ≤ amount) :
    unlicensedExportFine.expected .established amount =
      some (5 * amount, 10 * amount) :=
  fineBand_at_or_above_threshold 500000 5 10 500000 5000000 amount
    (by grind) h

theorem unlicensedExportFine_above_threshold :
    unlicensedExportFine.expected .established 510000 = some (2550000, 5100000) := by
  rw [unlicensedExportFine_at_or_above 510000 (by grind)]
  grind

theorem unlicensedExportFine_negative_none (amount : Rat) (h : amount < 0) :
    unlicensedExportFine.expected .established amount = none :=
  fineBand_negative_none 500000 5 10 500000 5000000 amount h

/-- 第35条第1款罚款档次：以欺骗、贿赂等不正当手段获取许可证件
或者非法转让许可证件，违法经营额二十万元以上的并处五倍以上
十倍以下罚款，没有或者不足二十万元的并处二十万元以上二百万元
以下罚款。 -/
@[legal_model] def licenceFraudFine :
    LegalModel (FactStatus → Rat → Option (Rat × Rat)) :=
  ⟨{ source := ⟨⟨.registered "cn_05_059", "2020-12-01", 35, "1"⟩,
        "以欺骗、贿赂等不正当手段获取管制物项出口许可证件，或者非法转让管制物项出口许可证件的，撤销许可，收缴出口许可证，没收违法所得，违法经营额二十万元以上的，并处违法经营额五倍以上十倍以下罚款；没有违法经营额或者违法经营额不足二十万元的，并处二十万元以上二百万元以下罚款。"⟩
     methods := [.literal]
     conclusion := "违法经营额二十万元以上的罚款为经营额五倍以上十倍以下，没有或者不足二十万元的为二十万元以上二百万元以下。"
     scopeNote := "不正当手段与非法转让的认定、撤销许可、收缴出口许可证与没收违法所得不在本模型内；经营额有无与数额由外部核定，未核定保留未定。"
     externalFacts := ["是否有违法经营额",
       "违法经营额（人民币元，精确有理数）"] },
   fineBand 200000 5 10 200000 2000000⟩

theorem licenceFraudFine_at_threshold :
    licenceFraudFine.expected .established 200000 =
      some (1000000, 2000000) := by
  simp only [licenceFraudFine]
  rw [fineBand_at_threshold 200000 5 10 200000 2000000 (by grind)]
  grind

theorem licenceFraudFine_below (amount : Rat)
    (h0 : 0 ≤ amount) (h : amount < 200000) :
    licenceFraudFine.expected .established amount =
      some (200000, 2000000) :=
  fineBand_below_threshold 200000 5 10 200000 2000000 amount h0 h

theorem licenceFraudFine_no_amount (amount : Rat) :
    licenceFraudFine.expected .negated amount =
      some (200000, 2000000) :=
  fineBand_no_amount 200000 5 10 200000 2000000 amount

theorem licenceFraudFine_undetermined (amount : Rat) :
    licenceFraudFine.expected .undetermined amount = none :=
  fineBand_undetermined 200000 5 10 200000 2000000 amount

theorem licenceFraudFine_at_or_above (amount : Rat) (h : 200000 ≤ amount) :
    licenceFraudFine.expected .established amount =
      some (5 * amount, 10 * amount) :=
  fineBand_at_or_above_threshold 200000 5 10 200000 2000000 amount
    (by grind) h

theorem licenceFraudFine_above_threshold :
    licenceFraudFine.expected .established 210000 = some (1050000, 2100000) := by
  rw [licenceFraudFine_at_or_above 210000 (by grind)]
  grind

theorem licenceFraudFine_negative_none (amount : Rat) (h : amount < 0) :
    licenceFraudFine.expected .established amount = none :=
  fineBand_negative_none 200000 5 10 200000 2000000 amount h

/-- 第35条第2款罚款档次：伪造、变造、买卖许可证件，违法经营额
五万元以上的并处五倍以上十倍以下罚款，没有或者不足五万元的
并处五万元以上五十万元以下罚款。 -/
@[legal_model] def licenceForgeryFine :
    LegalModel (FactStatus → Rat → Option (Rat × Rat)) :=
  ⟨{ source := ⟨⟨.registered "cn_05_059", "2020-12-01", 35, "2"⟩,
        "伪造、变造、买卖管制物项出口许可证件的，没收违法所得，违法经营额五万元以上的，并处违法经营额五倍以上十倍以下罚款；没有违法经营额或者违法经营额不足五万元的，并处五万元以上五十万元以下罚款。"⟩
     methods := [.literal]
     conclusion := "违法经营额五万元以上的罚款为经营额五倍以上十倍以下，没有或者不足五万元的为五万元以上五十万元以下。"
     scopeNote := "伪造、变造、买卖的认定与没收违法所得不在本模型内；经营额有无与数额由外部核定，未核定保留未定。"
     externalFacts := ["是否有违法经营额",
       "违法经营额（人民币元，精确有理数）"] },
   fineBand 50000 5 10 50000 500000⟩

theorem licenceForgeryFine_at_threshold :
    licenceForgeryFine.expected .established 50000 =
      some (250000, 500000) := by
  simp only [licenceForgeryFine]
  rw [fineBand_at_threshold 50000 5 10 50000 500000 (by grind)]
  grind

theorem licenceForgeryFine_below (amount : Rat)
    (h0 : 0 ≤ amount) (h : amount < 50000) :
    licenceForgeryFine.expected .established amount =
      some (50000, 500000) :=
  fineBand_below_threshold 50000 5 10 50000 500000 amount h0 h

theorem licenceForgeryFine_no_amount (amount : Rat) :
    licenceForgeryFine.expected .negated amount =
      some (50000, 500000) :=
  fineBand_no_amount 50000 5 10 50000 500000 amount

theorem licenceForgeryFine_undetermined (amount : Rat) :
    licenceForgeryFine.expected .undetermined amount = none :=
  fineBand_undetermined 50000 5 10 50000 500000 amount

theorem licenceForgeryFine_at_or_above (amount : Rat) (h : 50000 ≤ amount) :
    licenceForgeryFine.expected .established amount =
      some (5 * amount, 10 * amount) :=
  fineBand_at_or_above_threshold 50000 5 10 50000 500000 amount
    (by grind) h

theorem licenceForgeryFine_above_threshold :
    licenceForgeryFine.expected .established 60000 = some (300000, 600000) := by
  rw [licenceForgeryFine_at_or_above 60000 (by grind)]
  grind

theorem licenceForgeryFine_negative_none (amount : Rat) (h : amount < 0) :
    licenceForgeryFine.expected .established amount = none :=
  fineBand_negative_none 50000 5 10 50000 500000 amount h

/-- 第36条罚款档次：明知出口经营者从事违法行为仍为其提供代理、
货运、寄递、报关、第三方电子商务交易平台和金融等服务，违法
经营额十万元以上的并处三倍以上五倍以下罚款，没有或者不足
十万元的并处十万元以上五十万元以下罚款。 -/
@[legal_model] def knowingServiceFine :
    LegalModel (FactStatus → Rat → Option (Rat × Rat)) :=
  ⟨{ source := ⟨⟨.registered "cn_05_059", "2020-12-01", 36, "1"⟩,
        "明知出口经营者从事出口管制违法行为仍为其提供代理、货运、寄递、报关、第三方电子商务交易平台和金融等服务的，给予警告，责令停止违法行为，没收违法所得，违法经营额十万元以上的，并处违法经营额三倍以上五倍以下罚款；没有违法经营额或者违法经营额不足十万元的，并处十万元以上五十万元以下罚款。"⟩
     methods := [.literal]
     conclusion := "违法经营额十万元以上的罚款为经营额三倍以上五倍以下，没有或者不足十万元的为十万元以上五十万元以下。"
     scopeNote := "明知与提供服务的认定、警告、责令停止违法行为与没收违法所得不在本模型内；经营额有无与数额由外部核定，未核定保留未定。"
     externalFacts := ["是否有违法经营额",
       "违法经营额（人民币元，精确有理数）"] },
   fineBand 100000 3 5 100000 500000⟩

theorem knowingServiceFine_at_threshold :
    knowingServiceFine.expected .established 100000 =
      some (300000, 500000) := by
  simp only [knowingServiceFine]
  rw [fineBand_at_threshold 100000 3 5 100000 500000 (by grind)]
  grind

theorem knowingServiceFine_below (amount : Rat)
    (h0 : 0 ≤ amount) (h : amount < 100000) :
    knowingServiceFine.expected .established amount =
      some (100000, 500000) :=
  fineBand_below_threshold 100000 3 5 100000 500000 amount h0 h

theorem knowingServiceFine_no_amount (amount : Rat) :
    knowingServiceFine.expected .negated amount =
      some (100000, 500000) :=
  fineBand_no_amount 100000 3 5 100000 500000 amount

theorem knowingServiceFine_undetermined (amount : Rat) :
    knowingServiceFine.expected .undetermined amount = none :=
  fineBand_undetermined 100000 3 5 100000 500000 amount

theorem knowingServiceFine_at_or_above (amount : Rat) (h : 100000 ≤ amount) :
    knowingServiceFine.expected .established amount =
      some (3 * amount, 5 * amount) :=
  fineBand_at_or_above_threshold 100000 3 5 100000 500000 amount
    (by grind) h

theorem knowingServiceFine_above_threshold :
    knowingServiceFine.expected .established 110000 = some (330000, 550000) := by
  rw [knowingServiceFine_at_or_above 110000 (by grind)]
  grind

theorem knowingServiceFine_negative_none (amount : Rat) (h : amount < 0) :
    knowingServiceFine.expected .established amount = none :=
  fineBand_negative_none 100000 3 5 100000 500000 amount h

/-- 第37条罚款档次：违反本法规定与列入管控名单的进口商、最终用户
进行交易，违法经营额五十万元以上的并处十倍以上二十倍以下
罚款，没有或者不足五十万元的并处五十万元以上五百万元以下
罚款。 -/
@[legal_model] def controlListTradeFine :
    LegalModel (FactStatus → Rat → Option (Rat × Rat)) :=
  ⟨{ source := ⟨⟨.registered "cn_05_059", "2020-12-01", 37, "1"⟩,
        "出口经营者违反本法规定与列入管控名单的进口商、最终用户进行交易的，给予警告，责令停止违法行为，没收违法所得，违法经营额五十万元以上的，并处违法经营额十倍以上二十倍以下罚款；没有违法经营额或者违法经营额不足五十万元的，并处五十万元以上五百万元以下罚款；情节严重的，责令停业整顿，直至吊销相关管制物项出口经营资格。"⟩
     methods := [.literal]
     conclusion := "违反本法规定与列入管控名单的进口商、最终用户进行交易的，违法经营额五十万元以上的罚款为经营额十倍以上二十倍以下，没有或者不足五十万元的为五十万元以上五百万元以下。"
     scopeNote := "本模型只核违法已认定后的罚款档次：仅列入管控名单或与名单主体交易本身不推出违反本法规定（第18条另有特殊交易申请渠道），违反本法规定、管控名单与交易相对方的认定、警告、责令停止违法行为、没收违法所得与情节严重后果不在本模型内；经营额有无与数额由外部核定，未核定保留未定。"
     externalFacts := ["违反本法规定与列入管控名单的进口商、最终用户进行交易的认定",
       "是否有违法经营额",
       "违法经营额（人民币元，精确有理数）"] },
   fineBand 500000 10 20 500000 5000000⟩

theorem controlListTradeFine_at_threshold :
    controlListTradeFine.expected .established 500000 =
      some (5000000, 10000000) := by
  simp only [controlListTradeFine]
  rw [fineBand_at_threshold 500000 10 20 500000 5000000 (by grind)]
  grind

theorem controlListTradeFine_below (amount : Rat)
    (h0 : 0 ≤ amount) (h : amount < 500000) :
    controlListTradeFine.expected .established amount =
      some (500000, 5000000) :=
  fineBand_below_threshold 500000 10 20 500000 5000000 amount h0 h

theorem controlListTradeFine_no_amount (amount : Rat) :
    controlListTradeFine.expected .negated amount =
      some (500000, 5000000) :=
  fineBand_no_amount 500000 10 20 500000 5000000 amount

theorem controlListTradeFine_undetermined (amount : Rat) :
    controlListTradeFine.expected .undetermined amount = none :=
  fineBand_undetermined 500000 10 20 500000 5000000 amount

theorem controlListTradeFine_at_or_above (amount : Rat) (h : 500000 ≤ amount) :
    controlListTradeFine.expected .established amount =
      some (10 * amount, 20 * amount) :=
  fineBand_at_or_above_threshold 500000 10 20 500000 5000000 amount
    (by grind) h

theorem controlListTradeFine_above_threshold :
    controlListTradeFine.expected .established 510000 = some (5100000, 10200000) := by
  rw [controlListTradeFine_at_or_above 510000 (by grind)]
  grind

theorem controlListTradeFine_negative_none (amount : Rat) (h : amount < 0) :
    controlListTradeFine.expected .established amount = none :=
  fineBand_negative_none 500000 10 20 500000 5000000 amount h

/-- 第38条罚款与情节严重后果：拒绝、阻碍监督检查的并处十万元
以上三十万元以下罚款；情节严重的，责令停业整顿，直至吊销相关
管制物项出口经营资格。罚款档次不以违法经营额为据，拒绝、阻碍
未成立时本条不给出罚款，未定保留未定。 -/
@[legal_model] def obstructionFine :
    LegalModel (FactStatus → Option (Rat × Rat)) :=
  ⟨{ source := ⟨⟨.registered "cn_05_059", "2020-12-01", 38, "1"⟩,
        "出口经营者拒绝、阻碍监督检查的，给予警告，并处十万元以上三十万元以下罚款；情节严重的，责令停业整顿，直至吊销相关管制物项出口经营资格。"⟩
     methods := [.literal]
     conclusion := "拒绝、阻碍监督检查的罚款为十万元以上三十万元以下。"
     scopeNote := "拒绝、阻碍监督检查的认定与警告不在本模型内；情节严重后果另由本专题门控模型核验。"
     externalFacts := ["是否拒绝、阻碍监督检查"] },
   fun obstruction =>
     match obstruction with
     | .established => some (100000, 300000)
     | .negated => none
     | .undetermined => none⟩

theorem obstructionFine_established :
    obstructionFine.expected .established = some (100000, 300000) := by
  rfl

theorem obstructionFine_not_established_none (obstruction : FactStatus)
    (h : obstruction ≠ .established) :
    obstructionFine.expected obstruction = none := by
  cases obstruction <;> simp_all [obstructionFine]

/-- 第38条情节严重门控：拒绝、阻碍监督检查且情节严重的，责令
停业整顿直至吊销资格的后果成立；任一未成立则该后果不成立，
未定只在可能影响结果时传播。 -/
@[legal_model] def obstructionSeriousConsequence :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_059", "2020-12-01", 38, "1"⟩,
        "出口经营者拒绝、阻碍监督检查的，给予警告，并处十万元以上三十万元以下罚款；情节严重的，责令停业整顿，直至吊销相关管制物项出口经营资格。"⟩
     methods := [.literal]
     conclusion := "拒绝、阻碍监督检查且情节严重的，责令停业整顿直至吊销相关管制物项出口经营资格。"
     scopeNote := "停业整顿与吊销资格之间的裁量选择不在本模型内；情节严重由外部核定。"
     externalFacts := ["是否拒绝、阻碍监督检查", "是否情节严重"] },
   fun obstruction serious => obstruction.and serious⟩

theorem obstructionSeriousConsequence_established_iff
    (obstruction serious : FactStatus) :
    obstructionSeriousConsequence.expected obstruction serious =
        .established ↔
      obstruction = .established ∧ serious = .established := by
  cases obstruction <;> cases serious <;> decide

theorem obstructionSeriousConsequence_negated_cases :
    obstructionSeriousConsequence.expected .negated .undetermined =
        .negated ∧
      obstructionSeriousConsequence.expected .undetermined .negated =
        .negated ∧
      obstructionSeriousConsequence.expected .established .undetermined =
        .undetermined := by
  exact ⟨rfl, rfl, rfl⟩

theorem obstructionSeriousConsequence_negated_iff
    (obstruction serious : FactStatus) :
    obstructionSeriousConsequence.expected obstruction serious =
        .negated ↔
      obstruction = .negated ∨ serious = .negated := by
  cases obstruction <;> cases serious <;> decide

theorem obstructionSeriousConsequence_undetermined_iff
    (obstruction serious : FactStatus) :
    obstructionSeriousConsequence.expected obstruction serious =
        .undetermined ↔
      (obstruction ≠ .negated ∧ serious ≠ .negated) ∧
        (obstruction = .undetermined ∨ serious = .undetermined) := by
  cases obstruction <;> cases serious <;> decide

end CnLaw.Semantics.Economic.ExportControl.PenaltyBands
