import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国船舶吨税法》第2条、第4条第1款、第5条、第6条第2款、
第15条、第16条、第18条、第21条净吨位定义 ·
应纳税额、执照填发与继续有效、执照副本与罚款幅度

2017-12-27 通过，2018-07-01 施行（第22条），2018-10-26 修正版为现行
版本。全国目录按修正版施行日定位 cn_05_051。原文逐字核对仓库固定
镜像的逐条规范层（CnLawNational.N.Economic.S051）。

本专题只核：税目税率依照所附《吨税税目税率表》执行、按照净吨位和
执照期限征收、应纳税额按照净吨位乘以适用税率计算（净吨位以船籍国
（地区）政府签发或者授权签发的吨位证明书标明者为准）；应税船舶
负责人缴纳吨税或者提供担保后海关按照申领期限填发执照（义务触发
与按申领期限填发的履行合规分列，期限未知或者错发不影响义务已
发生）；执照期限内因税目税率调整或者船籍改变导致适用税率变化时
执照继续有效、因船籍改变的办理出入境手续时提供证明（第15条第2款
未明写第1款的有效期限制，证明义务并列文义读法与体系读法）；执照
期满前毁损或者遗失时应当书面申请副本（申请义务与申请后核发副本、
不再补税的效果分列，第16条未限定申请主体，本模型不另设主体
门控）；以及第18条两档罚款幅度，其中不缴或者少缴为与列明行为
并列的独立触发情形（两路径竞合时是否并罚、法定最低额与五倍上限
冲突时谁优先，条文未明示，属解释前提，本模型只核各自幅度交集）。第1、3、4条
第2款、8、10、12、14、17条已有既有模块登记，第9条免征已有既有
证明，本专题不重证；附表各档具体税率数值不在本专题内，适用税率
作为外部核定参数输入。净吨位与金额用精确有理数，可表示分档界限
两侧的分数值；负净吨位、负税率等非法输入不产生金额。条文只在前提
成立时给出结论的，前提被否定或者未定时保留未定，不编码为结论否定；
第18条不缴或者少缴税款低于四百元时，百分之五十至五倍与不低于
二千元两项下限、上限无共同取值，该张力如何处理待法学复核，本模型
只如实证明无共同取值，不虚构优先顺序。
-/

namespace CnLaw.Semantics.Economic.TonnageTax.AmountLicencePenalty
open CnLaw CnLaw.Organization

/-- 应纳税额（第5条，辅引第2条、第4条第1款、第21条净吨位定义）：
净吨位须为吨位证明书标明者，适用税率依照所附税目税率表核定，
应纳税额为净吨位乘以适用税率。净吨位来源未确认、净吨位为负或者
税率为负时不产生金额，不编码为零。 -/
@[legal_model] def taxPayable :
    LegalModel (FactStatus → Rat → Rat → Option Rat) :=
  ⟨{ source := ⟨⟨.registered "cn_05_051", "2018-10-26", 5, "1"⟩,
        "吨税的应纳税额按照船舶净吨位乘以适用税率计算。"⟩
     supporting :=
       [⟨⟨⟨.registered "cn_05_051", "2018-10-26", 2, "1"⟩,
          "吨税的税目、税率依照本法所附的《吨税税目税率表》执行。"⟩,
         .relatedProvision, "适用税率依照所附税目税率表核定。"⟩,
        ⟨⟨⟨.registered "cn_05_051", "2018-10-26", 4, "1"⟩,
          "吨税按照船舶净吨位和吨税执照期限征收。"⟩,
         .relatedProvision, "按照净吨位和执照期限征收。"⟩,
        ⟨⟨⟨.registered "cn_05_051", "2018-10-26", 21, "2"⟩,
          "净吨位，是指由船籍国（地区）政府签发或者授权签发的船舶吨位证明书上标明的净吨位。"⟩,
         .relatedProvision, "净吨位以吨位证明书标明者为准。"⟩]
     methods := [.literal, .systematic]
     conclusion := "应纳税额为船舶净吨位乘以依照所附税目税率表核定的适用税率。"
     scopeNote := "附表各档具体税率数值与执照期限选择不在本模型内，适用税率由外部核定；免征情形另核，本金额不排除免征。"
     externalFacts := ["净吨位是否为吨位证明书标明者",
       "船舶净吨位（净吨，精确有理数）",
       "依照所附税目税率表核定的适用税率（元/净吨，精确有理数）"] },
   fun certified tonnage rate =>
     if certified = .established ∧ 0 ≤ tonnage ∧ 0 ≤ rate
     then some (tonnage * rate) else none⟩

theorem taxPayable_of_established (tonnage rate : Rat)
    (ht : 0 ≤ tonnage) (hr : 0 ≤ rate) :
    taxPayable.expected .established tonnage rate =
      some (tonnage * rate) := by
  simp [taxPayable, ht, hr]

theorem taxPayable_unestablished_none (status : FactStatus)
    (tonnage rate : Rat) (h : status ≠ .established) :
    taxPayable.expected status tonnage rate = none := by
  simp [taxPayable, h]

theorem taxPayable_invalid_none (tonnage rate : Rat)
    (h : tonnage < 0 ∨ rate < 0) :
    taxPayable.expected .established tonnage rate = none := by
  simp only [taxPayable]
  split
  · rename_i hc
    rcases h with h | h <;> grind
  · rfl

theorem taxPayable_monotone_tonnage (a b rate : Rat)
    (ha : 0 ≤ a) (hab : a ≤ b) (hr : 0 ≤ rate) :
    ∃ x y, taxPayable.expected .established a rate = some x ∧
      taxPayable.expected .established b rate = some y ∧ x ≤ y := by
  refine ⟨a * rate, b * rate, taxPayable_of_established a rate ha hr,
    taxPayable_of_established b rate (by grind) hr, ?_⟩
  have h1 : 0 ≤ (b - a) * rate := Rat.mul_nonneg (by grind) hr
  grind

theorem taxPayable_zero_tonnage (rate : Rat) (hr : 0 ≤ rate) :
    taxPayable.expected .established 0 rate = some 0 := by
  rw [taxPayable_of_established 0 rate (by grind) hr]
  grind

-- 分档界限两侧的分数净吨位均可表示：2000.5 净吨乘以每净吨 12.6 元。
example : taxPayable.expected .established (4001 / 2) (63 / 5) =
    some (252063 / 10) := by decide +kernel

/-- 执照填发（第6条第2款，辅引第6条第1款）：应税船舶负责人缴纳
吨税或者提供担保后，海关按照其申领的执照期限填发吨税执照。义务
触发与期限履行分列：第一分量为填发义务是否已发生，只取决于主体
与缴纳、担保至少其一，不取决于实际填发期限是否与申领期限一致
（期限未知或者错发时义务仍已发生）；第二分量为期限履行合规，
义务已发生且填发期限与申领期限一致时合规、错发时不合规（否定），
期限未核时未定。义务未触发时两分量均保留未定，不推定海关不得
填发。 -/
@[legal_model] def licenceIssuance :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_051", "2018-10-26", 6, "2"⟩,
        "应税船舶负责人缴纳吨税或者提供担保后，海关按照其申领的执照期限填发吨税执照。"⟩
     supporting :=
       [⟨⟨⟨.registered "cn_05_051", "2018-10-26", 6, "1"⟩,
          "吨税由海关负责征收。"⟩,
         .relatedProvision, "吨税由海关负责征收。"⟩]
     methods := [.literal, .systematic]
     conclusion := "应税船舶负责人缴纳吨税或者提供担保后，海关负有按照其申领的执照期限填发吨税执照的义务；义务触发不取决于填发期限是否相符，错发为履行不合规。"
     scopeNote := "第一分量为义务触发、第二分量为期限履行合规；担保的财产权利范围按第13条另核；义务未触发时本条无结论，不推定不得填发。"
     externalFacts := ["行为人是否为应税船舶负责人",
       "是否已缴纳吨税", "是否已提供担保",
       "填发期限是否与其申领的执照期限一致"] },
   fun actor paid guarantee termMatches =>
     (if actor = .established ∧
         (paid.or guarantee) = .established
      then .established else .undetermined,
      if actor = .established ∧
          (paid.or guarantee) = .established
      then termMatches else .undetermined)⟩

theorem licenceIssuance_duty_iff
    (actor paid guarantee termMatches : FactStatus) :
    (licenceIssuance.expected actor paid guarantee termMatches).1 =
        .established ↔
      actor = .established ∧
        (paid = .established ∨ guarantee = .established) := by
  cases actor <;> cases paid <;> cases guarantee <;>
    cases termMatches <;> decide

/-- 义务触发不取决于填发结果：已缴税或者已担保时，无论填发期限
相符、未核还是错发，第一分量均为义务已发生。 -/
theorem licenceIssuance_duty_independent_of_term
    (actor paid guarantee termMatches termMatches' : FactStatus) :
    (licenceIssuance.expected actor paid guarantee termMatches).1 =
      (licenceIssuance.expected actor paid guarantee termMatches').1 := by
  cases actor <;> cases paid <;> cases guarantee <;>
    cases termMatches <;> cases termMatches' <;> decide

theorem licenceIssuance_compliance_iff
    (actor paid guarantee termMatches : FactStatus) :
    (licenceIssuance.expected actor paid guarantee termMatches).2 =
        .established ↔
      actor = .established ∧
        (paid = .established ∨ guarantee = .established) ∧
        termMatches = .established := by
  cases actor <;> cases paid <;> cases guarantee <;>
    cases termMatches <;> decide

/-- 错发不合规：义务已发生而填发期限与申领期限不一致时，第二
分量为否定；反之第二分量否定必然义务已发生且期限不一致。 -/
theorem licenceIssuance_compliance_negated_iff
    (actor paid guarantee termMatches : FactStatus) :
    (licenceIssuance.expected actor paid guarantee termMatches).2 =
        .negated ↔
      actor = .established ∧
        (paid = .established ∨ guarantee = .established) ∧
        termMatches = .negated := by
  cases actor <;> cases paid <;> cases guarantee <;>
    cases termMatches <;> decide

theorem licenceIssuance_never_negated
    (actor paid guarantee termMatches : FactStatus) :
    (licenceIssuance.expected actor paid guarantee termMatches).1 ≠
      .negated := by
  cases actor <;> cases paid <;> cases guarantee <;>
    cases termMatches <;> decide

theorem licenceIssuance_undetermined_propagates :
    licenceIssuance.expected .established .established .negated
        .undetermined = (.established, .undetermined) ∧
      licenceIssuance.expected .established .negated .established
        .negated = (.established, .negated) ∧
      licenceIssuance.expected .established .undetermined .negated
        .established = (.undetermined, .undetermined) ∧
      licenceIssuance.expected .negated .established .negated
        .established = (.undetermined, .undetermined) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- 税率变化时执照继续有效与证明义务（第15条）：期限内因税目税率
调整或者船籍改变导致适用税率变化的，执照继续有效；其中因船籍
改变的，办理出入境手续时应当提供船籍改变的证明文件。第2款未
明写第1款「在吨税执照期限内」的限制，故证明义务并列两读法：
第二分量为文义读法（只按第2款明文：因船籍改变导致适用税率
变化且办理出入境手续），第三分量为体系读法（另加仍在执照期限内
的推定条件）。有效期未核时文义读法可已成立而体系读法保留未定，
不把推定条件写成明文。仅因税目税率调整的，两读法均不给出证明
义务结论，保留未定。 -/
@[legal_model] def rateChangeContinuation :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_051", "2018-10-26", 15, "1"⟩,
        "应税船舶在吨税执照期限内，因税目税率调整或者船籍改变而导致适用税率变化的，吨税执照继续有效。"⟩
     supporting :=
       [⟨⟨⟨.registered "cn_05_051", "2018-10-26", 15, "2"⟩,
          "因船籍改变而导致适用税率变化的，应税船舶在办理出入境手续时，应当提供船籍改变的证明文件。"⟩,
         .relatedProvision, "因船籍改变的办理出入境手续时提供证明文件。"⟩]
     methods := [.literal, .systematic]
     conclusion := "期限内因税目税率调整或者船籍改变导致适用税率变化，执照继续有效；因船籍改变的办理出入境手续时提供证明文件（文义读法不含有效期限制，体系读法另加该推定条件）。"
     scopeNote := "第一分量为继续有效、第二分量为证明义务文义读法、第三分量为证明义务体系读法；不触发本条不等于执照失效；仅税目税率调整时证明义务两读法均无结论；何种读法为准待法学复核。"
     externalFacts := ["是否在吨税执照期限内",
       "适用税率变化是否因税目税率调整或者船籍改变导致",
       "适用税率变化是否因船籍改变导致",
       "是否办理出入境手续"] },
   fun active caused causedByFlag clearance =>
     (if active = .established ∧ caused = .established
      then .established else .undetermined,
      if caused = .established ∧
          causedByFlag = .established ∧ clearance = .established
      then .established else .undetermined,
      if active = .established ∧ caused = .established ∧
          causedByFlag = .established ∧ clearance = .established
      then .established else .undetermined)⟩

theorem rateChangeContinuation_continues_iff
    (active caused causedByFlag clearance : FactStatus) :
    (rateChangeContinuation.expected active caused causedByFlag
        clearance).1 = .established ↔
      active = .established ∧ caused = .established := by
  cases active <;> cases caused <;> cases causedByFlag <;>
    cases clearance <;> decide

theorem rateChangeContinuation_proof_literal_iff
    (active caused causedByFlag clearance : FactStatus) :
    (rateChangeContinuation.expected active caused causedByFlag
        clearance).2.1 = .established ↔
      caused = .established ∧ causedByFlag = .established ∧
        clearance = .established := by
  cases active <;> cases caused <;> cases causedByFlag <;>
    cases clearance <;> decide

theorem rateChangeContinuation_proof_systematic_iff
    (active caused causedByFlag clearance : FactStatus) :
    (rateChangeContinuation.expected active caused causedByFlag
        clearance).2.2 = .established ↔
      active = .established ∧ caused = .established ∧
        causedByFlag = .established ∧ clearance = .established := by
  cases active <;> cases caused <;> cases causedByFlag <;>
    cases clearance <;> decide

theorem rateChangeContinuation_schedule_only :
    rateChangeContinuation.expected .established .established
        .negated .established =
        (.established, .undetermined, .undetermined) ∧
      rateChangeContinuation.expected .established .established
        .established .established =
        (.established, .established, .established) ∧
      rateChangeContinuation.expected .undetermined .established
        .established .established =
        (.undetermined, .established, .undetermined) ∧
      rateChangeContinuation.expected .negated .established
        .established .established =
        (.undetermined, .established, .undetermined) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- 执照副本与不再补税（第16条）：吨税执照在期满前毁损或者遗失的，
应当向原发照海关书面申请核发吨税执照副本，不再补税。书面申请
义务与申请后效果分列：第一分量为申请义务，期满前毁损或者遗失
即成立，不以已经申请为前提；第二、第三分量为申请后效果，另须
已向原发照海关书面申请，核发副本义务成立且补税被明确否定。
条文未限定申请主体，本模型不另设主体门控；未申请时不推定仍须
补税。 -/
@[legal_model] def duplicateLicence :
    LegalModel (FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_051", "2018-10-26", 16, "1"⟩,
        "吨税执照在期满前毁损或者遗失的，应当向原发照海关书面申请核发吨税执照副本，不再补税。"⟩
     methods := [.literal]
     conclusion := "执照期满前毁损或者遗失的，应当向原发照海关书面申请副本；已书面申请的，核发副本且不再补税。"
     scopeNote := "第一分量为书面申请义务、第二分量为核发副本义务、第三分量为补税地位；期满后毁损或者遗失不在本条内；未申请时不推定仍须补税；条文未限定申请主体，不另设主体门控。"
     externalFacts := ["吨税执照是否在期满前毁损",
       "吨税执照是否在期满前遗失",
       "是否已向原发照海关书面申请核发副本"] },
   fun damaged lost applied =>
     (if (damaged.or lost) = .established
      then .established else .undetermined,
      if (damaged.or lost) = .established ∧
          applied = .established
      then (.established, .negated)
      else (.undetermined, .undetermined))⟩

theorem duplicateLicence_applicationDuty_iff
    (damaged lost applied : FactStatus) :
    (duplicateLicence.expected damaged lost applied).1 =
        .established ↔
      damaged = .established ∨ lost = .established := by
  cases damaged <;> cases lost <;> cases applied <;> decide

theorem duplicateLicence_iff
    (damaged lost applied : FactStatus) :
    duplicateLicence.expected damaged lost applied =
        (.established, .established, .negated) ↔
      (damaged = .established ∨ lost = .established) ∧
        applied = .established := by
  cases damaged <;> cases lost <;> cases applied <;> decide

theorem duplicateLicence_undetermined_propagates :
    duplicateLicence.expected .established .negated .negated =
        (.established, .undetermined, .undetermined) ∧
      duplicateLicence.expected .undetermined .negated
          .established = (.undetermined, .undetermined, .undetermined) ∧
      duplicateLicence.expected .established .negated
          .undetermined = (.established, .undetermined, .undetermined) ∧
      duplicateLicence.expected .negated .established
          .established = (.established, .established, .negated) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- 第18条第一档罚款幅度：应税船舶有列明行为之一的，由海关责令
限期改正，处二千元以上三万元以下的罚款。行为成立时，罚款在
二千元至三万元之间（含两端）为幅度内，幅度外为幅度外；行为被
否定或者未定时本条不给出幅度结论，保留未定。 -/
@[legal_model] def baseFine :
    LegalModel (FactStatus → Rat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_051", "2018-10-26", 18, "1"⟩,
        "应税船舶有下列行为之一的，由海关责令限期改正，处二千元以上三万元以下的罚款；不缴或者少缴应纳税款的，处不缴或者少缴税款百分之五十以上五倍以下的罚款，但罚款不得低于二千元："⟩
     methods := [.literal]
     conclusion := "有列明行为之一的，罚款幅度为二千元以上三万元以下，含两端。"
     scopeNote := "列明行为的逐项核对由外部完成；责令限期改正的期限不在本模型内；本档与不缴少缴档并列独立核对属解释前提，两路径竞合时是否并罚条文未明示，本模型不决定。"
     externalFacts := ["应税船舶是否有第18条列明行为之一",
       "拟处罚款金额（人民币元，精确有理数）"] },
   fun violation fine =>
     if violation = .established then
       if 2000 ≤ fine ∧ fine ≤ 30000 then .established else .negated
     else .undetermined⟩

theorem baseFine_established_iff (violation : FactStatus) (fine : Rat) :
    baseFine.expected violation fine = .established ↔
      violation = .established ∧ 2000 ≤ fine ∧ fine ≤ 30000 := by
  cases violation <;> simp [baseFine] <;> grind

theorem baseFine_negated_iff (violation : FactStatus) (fine : Rat) :
    baseFine.expected violation fine = .negated ↔
      violation = .established ∧ (fine < 2000 ∨ 30000 < fine) := by
  cases violation <;> simp [baseFine] <;> grind

theorem baseFine_undetermined_iff (violation : FactStatus)
    (fine : Rat) :
    baseFine.expected violation fine = .undetermined ↔
      violation ≠ .established := by
  cases violation
  · simp only [baseFine, ↓reduceIte, ne_eq, not_true_eq_false,
      iff_false]
    by_cases h : 2000 ≤ fine ∧ fine ≤ 30000 <;> simp [h]
  · simp [baseFine]
  · simp [baseFine]

theorem baseFine_boundaries :
    baseFine.expected .established 2000 = .established ∧
      baseFine.expected .established 30000 = .established ∧
      baseFine.expected .established (3999 / 2) = .negated ∧
      baseFine.expected .established (60001 / 2) = .negated ∧
      baseFine.expected .undetermined 2000 = .undetermined ∧
      baseFine.expected .negated 2000 = .undetermined := by
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl⟩ <;> simp [baseFine] <;> grind

/-- 第18条不缴或者少缴税款的罚款幅度：处不缴或者少缴税款百分之
五十以上五倍以下的罚款，但罚款不得低于二千元。不缴或者少缴是与
列明行为并列的独立触发情形，不以列明行为成立为前提；该情形成立
且不缴或者少缴税款为正数时，三项约束同时满足为幅度内；该情形
未确认或者无不缴少缴税款时本档不给出结论，保留未定。 -/
@[legal_model] def unpaidFine :
    LegalModel (FactStatus → Rat → Rat → FactStatus) :=
  ⟨{ source := baseFine.reading.source
     methods := [.literal]
     conclusion := "不缴或者少缴税款的，罚款为该税款百分之五十以上五倍以下且不低于二千元，含各端。"
     scopeNote := "不缴或者少缴税款低于四百元时三项约束无共同取值，法定最低额二千元与五倍上限冲突时谁优先条文未明示，属解释前提，本模型只核三项约束的纯交集、不虚构优先顺序；与列明行为档竞合时是否并罚亦未决定。"
     externalFacts := ["是否不缴或者少缴应纳税款（第18条独立触发情形，不以列明行为为前提）",
       "不缴或者少缴税款金额（人民币元，精确有理数）",
       "拟处罚款金额（人民币元，精确有理数）"] },
   fun unpaidConduct unpaid fine =>
     if unpaidConduct = .established ∧ 0 < unpaid then
       if 2000 ≤ fine ∧ unpaid / 2 ≤ fine ∧ fine ≤ 5 * unpaid
       then .established else .negated
     else .undetermined⟩

theorem unpaidFine_established_iff (unpaidConduct : FactStatus)
    (unpaid fine : Rat) :
    unpaidFine.expected unpaidConduct unpaid fine = .established ↔
      unpaidConduct = .established ∧ 0 < unpaid ∧ 2000 ≤ fine ∧
        unpaid / 2 ≤ fine ∧ fine ≤ 5 * unpaid := by
  cases unpaidConduct <;> simp [unpaidFine] <;> grind

theorem unpaidFine_negated_iff (unpaidConduct : FactStatus)
    (unpaid fine : Rat) :
    unpaidFine.expected unpaidConduct unpaid fine = .negated ↔
      unpaidConduct = .established ∧ 0 < unpaid ∧
        (fine < 2000 ∨ fine < unpaid / 2 ∨ 5 * unpaid < fine) := by
  cases unpaidConduct <;> simp [unpaidFine] <;> grind

theorem unpaidFine_undetermined_iff (unpaidConduct : FactStatus)
    (unpaid fine : Rat) :
    unpaidFine.expected unpaidConduct unpaid fine = .undetermined ↔
      unpaidConduct ≠ .established ∨ unpaid ≤ 0 := by
  cases unpaidConduct <;> simp [unpaidFine] <;> grind

theorem unpaidFine_boundaries :
    unpaidFine.expected .established 10000 5000 = .established ∧
      unpaidFine.expected .established 10000 50000 = .established ∧
      unpaidFine.expected .established 10000 4999 = .negated ∧
      unpaidFine.expected .established 400 2000 = .established ∧
      unpaidFine.expected .established 0 2000 = .undetermined ∧
      unpaidFine.expected .undetermined 10000 5000 = .undetermined := by
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl⟩ <;> simp [unpaidFine] <;> grind

/-- 不缴或者少缴税款为正数但低于四百元时，五倍上限低于二千元
下限，三项约束无共同取值：任何罚款金额都不在幅度内。 -/
theorem unpaidFine_empty_below_400 (unpaid : Rat)
    (hpos : 0 < unpaid) (hlt : unpaid < 400) (fine : Rat) :
    unpaidFine.expected .established unpaid fine = .negated := by
  simp only [unpaidFine, hpos, and_true, ↓reduceIte]
  split
  · rename_i hc
    grind
  · rfl

/-- 不缴或者少缴税款达到四百元时幅度非空：取二千元与该税款
百分之五十中的较大者即在幅度内。 -/
theorem unpaidFine_nonempty_at_least_400 (unpaid : Rat)
    (h : 400 ≤ unpaid) :
    ∃ fine, unpaidFine.expected .established unpaid fine =
      .established := by
  by_cases hle : unpaid ≤ 4000
  · refine ⟨2000, ?_⟩
    rw [unpaidFine_established_iff]
    refine ⟨rfl, by grind, by grind, by grind, by grind⟩
  · refine ⟨unpaid / 2, ?_⟩
    rw [unpaidFine_established_iff]
    refine ⟨rfl, by grind, by grind, by grind, by grind⟩

/-- 不缴或者少缴税款恰为四百元时，幅度内罚款唯一，为二千元。 -/
theorem unpaidFine_unique_at_400 (fine : Rat) :
    unpaidFine.expected .established 400 fine = .established ↔
      fine = 2000 := by
  rw [unpaidFine_established_iff]
  constructor
  · rintro ⟨-, -, h1, -, h2⟩
    grind
  · rintro rfl
    refine ⟨rfl, by grind, by grind, by grind, by grind⟩

-- 法源定位回归。仅扰动条号不会改变计算结果，须另查主引与辅引。
example :
    ([taxPayable.reading.source, licenceIssuance.reading.source,
      rateChangeContinuation.reading.source,
      duplicateLicence.reading.source, baseFine.reading.source,
      unpaidFine.reading.source] ++
      taxPayable.reading.supporting.map (·.source) ++
      licenceIssuance.reading.supporting.map (·.source) ++
      rateChangeContinuation.reading.supporting.map (·.source)).map
        (fun x => (x.provision.article, x.provision.paragraph)) =
      [(5, "1"), (6, "2"), (15, "1"), (16, "1"), (18, "1"), (18, "1"),
       (2, "1"), (4, "1"), (21, "2"), (6, "1"), (15, "2")] := by
  decide

end CnLaw.Semantics.Economic.TonnageTax.AmountLicencePenalty
