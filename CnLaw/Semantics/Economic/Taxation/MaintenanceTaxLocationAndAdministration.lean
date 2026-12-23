import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国城市维护建设税法》第2条第3款、第4条第2款、
第9条、第10条 · 纳税人所在地确定、计税依据办法授权、
征收管理与法律责任

2020-08-11 通过，2021-09-01 施行，全法共11条。原文逐字核对
仓库固定镜像的逐条规范层（CnLawNational.N.Economic.S057）。

本专题只核四处：第2条第3款计税依据具体确定办法由国务院规定
并报全国人民代表大会常务委员会备案；第4条第2款纳税人所在地
为住所地或者与生产经营活动相关的其他地点、具体地点由省、
自治区、直辖市确定，并据此衔接第4条第1款三档税率；第9条由
税务机关依照本法和税收征收管理法征收管理；第10条纳税人、
税务机关及其工作人员三类主体违反本法规定追究法律责任。
第11条施行与同时废止属明示效力条款，按仓库规范应经共享效力
事件登记建模，本法尚未登记入共享登记，本专题不另设本地日期
比较，待登记后另行绑定。

既有登记第1、6、7、8条（主体、减免授权、纳税义务发生时间、
扣缴）与第2条计税依据登记不重证；第2条第1、2款计税依据与
扣除、第3条进口不征收、第4条第1款税率档次、第5条应纳税额
计算已有既有模块，本专题仅以第4条第1款为支撑条款核对省级
确定地点所对应的适用税率，不重证其计算。

省级具体地点属外部配置：配置键含省级行政区、纳税人具体地点与年度三个维度，
条文不保证同一省级行政区各年度、各具体地点确定结果恒同，市区、县城或者镇、其他地区三档可并存；配置给出的税率
只接受第4条第1款三档（百分之七、百分之五、百分之一），
档外数值属非法配置，不产生结果。资格或者事实未定时按强
克莱尼三值语义传播：未定只在可能影响结果时使结果未定，
已有分支确立或者已有合取项被否定而恒定结果时不污染结果。
条文不适用的情形返回无结果，不编码为零税率或者结论否定。
-/

namespace CnLaw.Semantics.Economic.Taxation.MaintenanceTaxLocationAndAdministration
open CnLaw CnLaw.Organization

/-- 第2条第3款计税依据具体确定办法的授权与备案缺口：
办法尚未由国务院规定时确定办法缺口成立；办法已规定而
未报全国人民代表大会常务委员会备案时备案缺口成立。
两项缺口分别核对，任一事实未定只在可能影响该缺口时
使该缺口未定。 -/
@[legal_model] structure BaseMethodResult where
  determinationGap : FactStatus
  filingGap : FactStatus

@[legal_model] def baseMethod :
    LegalModel (FactStatus → FactStatus → BaseMethodResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_057", "2021-09-01", 2, "3"⟩,
        "城市维护建设税计税依据的具体确定办法，由国务院依据本法和有关税收法律、行政法规规定，报全国人民代表大会常务委员会备案"⟩
     methods := [.literal]
     conclusion := "计税依据具体确定办法由国务院规定并报全国人民代表大会常务委员会备案；未规定或者已规定未备案分别构成缺口。"
     scopeNote := "只核第2条第3款授权与备案两项缺口；不推定办法的具体内容、个案计税依据的确定结果或者欠缺备案的效力后果。"
     externalFacts := ["国务院是否已依据本法和有关税收法律、行政法规规定计税依据的具体确定办法",
       "已规定的办法是否已报全国人民代表大会常务委员会备案"] },
   fun issued filed => ⟨issued.not, issued.and filed.not⟩⟩

theorem baseMethod_determinationGap_iff (issued filed : FactStatus) :
    (baseMethod.expected issued filed).determinationGap = .established ↔
      issued = .negated := by
  simp only [baseMethod]
  cases issued <;> decide

theorem baseMethod_filingGap_iff (issued filed : FactStatus) :
    (baseMethod.expected issued filed).filingGap = .established ↔
      issued = .established ∧ filed = .negated := by
  simp only [baseMethod]
  cases issued <;> cases filed <;> decide

theorem baseMethod_determinationGap_negated_iff (issued filed : FactStatus) :
    (baseMethod.expected issued filed).determinationGap = .negated ↔
      issued = .established := by
  simp only [baseMethod]
  cases issued <;> decide

theorem baseMethod_determinationGap_undetermined_iff
    (issued filed : FactStatus) :
    (baseMethod.expected issued filed).determinationGap = .undetermined ↔
      issued = .undetermined := by
  simp only [baseMethod]
  cases issued <;> decide

theorem baseMethod_filingGap_negated_iff (issued filed : FactStatus) :
    (baseMethod.expected issued filed).filingGap = .negated ↔
      issued = .negated ∨ filed = .established := by
  simp only [baseMethod]
  cases issued <;> cases filed <;> decide

theorem baseMethod_filingGap_undetermined_iff
    (issued filed : FactStatus) :
    (baseMethod.expected issued filed).filingGap = .undetermined ↔
      (issued = .established ∧ filed = .undetermined) ∨
        (issued = .undetermined ∧ filed ≠ .established) := by
  simp only [baseMethod]
  cases issued <;> cases filed <;> decide

theorem baseMethod_gaps_not_both_established
    (issued filed : FactStatus) :
    ¬ ((baseMethod.expected issued filed).determinationGap =
        .established ∧
      (baseMethod.expected issued filed).filingGap = .established) := by
  cases issued <;> cases filed <;> decide

theorem baseMethod_undetermined_propagation :
    (baseMethod.expected .undetermined .negated).determinationGap =
        .undetermined ∧
      (baseMethod.expected .undetermined .negated).filingGap =
        .undetermined ∧
      (baseMethod.expected .negated .undetermined).filingGap =
        .negated ∧
      (baseMethod.expected .established .undetermined).filingGap =
        .undetermined := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem baseMethod_complete :
    (baseMethod.expected .established .established).determinationGap =
        .negated ∧
      (baseMethod.expected .established .established).filingGap =
        .negated := by
  exact ⟨rfl, rfl⟩

/-- 第4条第2款纳税人所在地：住所地或者与纳税人生产经营
活动相关的其他地点任一确立，所在地条件即确立；两者均
被否定才否定；一未定一否定时保持未定。 -/
@[legal_model] def taxpayerLocation :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_057", "2021-09-01", 4, "2"⟩,
        "前款所称纳税人所在地，是指纳税人住所地或者与纳税人生产经营活动相关的其他地点，具体地点由省、自治区、直辖市确定"⟩
     methods := [.literal]
     conclusion := "纳税人住所地或者与生产经营活动相关的其他地点任一确立，即满足纳税人所在地条件。"
     scopeNote := "只核第4条第2款所在地的两类地点构成；具体地点由省、自治区、直辖市确定的结果属外部配置，见适用税率模型。"
     externalFacts := ["候选地点是否为纳税人住所地",
       "候选地点是否为与纳税人生产经营活动相关的其他地点"] },
   fun residence otherPlace => residence.or otherPlace⟩

theorem taxpayerLocation_established_iff
    (residence otherPlace : FactStatus) :
    taxpayerLocation.expected residence otherPlace = .established ↔
      residence = .established ∨ otherPlace = .established := by
  cases residence <;> cases otherPlace <;> decide

theorem taxpayerLocation_negated_iff
    (residence otherPlace : FactStatus) :
    taxpayerLocation.expected residence otherPlace = .negated ↔
      residence = .negated ∧ otherPlace = .negated := by
  cases residence <;> cases otherPlace <;> decide

theorem taxpayerLocation_undetermined :
    taxpayerLocation.expected .undetermined .negated = .undetermined ∧
      taxpayerLocation.expected .negated .undetermined = .undetermined ∧
      taxpayerLocation.expected .established .undetermined =
        .established := by
  exact ⟨rfl, rfl, rfl⟩

/-- 第4条第2款省级确定具体地点衔接第4条第1款三档税率：
外部配置以（省级行政区，具体地点，年度）为键给出该
年度该具体地点确定的适用税率；所在地条件确立且配置税率恰为百分之七、
百分之五、百分之一三档之一时给出该税率。所在地未定
或者被否定、配置缺失、配置税率在三档之外时均不产生
结果，不编码为零税率。 -/
@[legal_model] def applicableRate :
    LegalModel ((Nat → Nat → Nat → Option Rat) → Nat → Nat → Nat →
      FactStatus → Option Rat) :=
  ⟨{ source := ⟨⟨.registered "cn_05_057", "2021-09-01", 4, "2"⟩,
        "前款所称纳税人所在地，是指纳税人住所地或者与纳税人生产经营活动相关的其他地点，具体地点由省、自治区、直辖市确定"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_05_057", "2021-09-01", 4, "1"⟩,
       "城市维护建设税税率如下：（一）纳税人所在地在市区的，税率为百分之七；（二）纳税人所在地在县城、镇的，税率为百分之五；（三）纳税人所在地不在市区、县城或者镇的，税率为百分之一"⟩,
       .relatedProvision, "省级确定具体地点后，适用税率只能是市区百分之七、县城或者镇百分之五、其他地区百分之一三档之一。"⟩]
     conclusion := "所在地条件确立且省级配置在该年度给出的税率为法定三档之一时，适用税率即该档税率。"
     scopeNote := "只核省级确定地点与三档税率的衔接；配置键含省级行政区、具体地点与年度，条文不保证各年度、各具体地点确定结果恒同；应纳税额计算不在本模型内。"
     externalFacts := ["省、自治区、直辖市在该年度为该具体地点确定的适用税率档次",
       "纳税人所在地条件是否确立"] },
   fun config province place year location =>
     match location with
     | .established =>
       match config province place year with
       | some rate =>
         if rate = 7 / 100 ∨ rate = 5 / 100 ∨ rate = 1 / 100 then
           some rate
         else none
       | none => none
     | .negated => none
     | .undetermined => none⟩

theorem applicableRate_formula (config : Nat → Nat → Nat → Option Rat)
    (province place year : Nat) (rate : Rat)
    (hconfig : config province place year = some rate)
    (hrate : rate = 7 / 100 ∨ rate = 5 / 100 ∨ rate = 1 / 100) :
    applicableRate.expected config province place year .established =
      some rate := by
  simp [applicableRate, hconfig, hrate]

theorem applicableRate_is_statutory_tier
    (config : Nat → Nat → Nat → Option Rat) (province place year : Nat)
    (rate : Rat)
    (h : applicableRate.expected config province place year .established =
      some rate) :
    rate = 7 / 100 ∨ rate = 5 / 100 ∨ rate = 1 / 100 := by
  simp only [applicableRate] at h
  split at h
  · split at h
    · injection h with h'; rw [← h']; assumption
    · simp at h
  · simp at h

theorem applicableRate_bounds (config : Nat → Nat → Nat → Option Rat)
    (province place year : Nat) (rate : Rat)
    (h : applicableRate.expected config province place year .established =
      some rate) :
    1 / 100 ≤ rate ∧ rate ≤ 7 / 100 := by
  rcases applicableRate_is_statutory_tier config province place year rate h with
    rfl | rfl | rfl <;> grind

theorem applicableRate_invalid_config_none
    (config : Nat → Nat → Nat → Option Rat) (province place year : Nat)
    (rate : Rat) (hconfig : config province place year = some rate)
    (hrate : ¬ (rate = 7 / 100 ∨ rate = 5 / 100 ∨ rate = 1 / 100)) :
    applicableRate.expected config province place year .established =
      none := by
  simp [applicableRate, hconfig, hrate]

theorem applicableRate_missing_or_unlocated_none
    (config : Nat → Nat → Nat → Option Rat) (province place year : Nat)
    (hconfig : config province place year = none) :
    applicableRate.expected config province place year .established = none ∧
      applicableRate.expected config province place year .undetermined =
        none ∧
      applicableRate.expected config province place year .negated = none := by
  simp [applicableRate, hconfig]

theorem applicableRate_nonestablished_location_none
    (config : Nat → Nat → Nat → Option Rat) (province place year : Nat)
    (location : FactStatus) (h : location ≠ .established) :
    applicableRate.expected config province place year location = none := by
  cases location with
  | established => exact absurd rfl h
  | negated => rfl
  | undetermined => rfl

theorem applicableRate_configured_but_unlocated_none :
    applicableRate.expected (fun _ _ _ => some (7 / 100)) 1 1 2024
        .undetermined = none ∧
      applicableRate.expected (fun _ _ _ => some (7 / 100)) 1 1 2024
        .negated = none ∧
      applicableRate.expected (fun _ _ _ => some (7 / 100)) 1 1 2024
        .established = some (7 / 100) := by
  exact ⟨rfl, rfl, by simp [applicableRate]⟩

theorem applicableRate_years_may_differ :
    ∃ config : Nat → Nat → Nat → Option Rat,
      applicableRate.expected config 1 1 2024 .established =
          some (7 / 100) ∧
        applicableRate.expected config 1 1 2025 .established =
          some (5 / 100) := by
  refine ⟨fun _ _ year => if year = 2024 then some (7 / 100)
    else some (5 / 100), ?_, ?_⟩ <;> simp [applicableRate]

theorem applicableRate_locations_may_differ :
    ∃ config : Nat → Nat → Nat → Option Rat,
      applicableRate.expected config 1 1 2024 .established =
          some (7 / 100) ∧
        applicableRate.expected config 1 2 2024 .established =
          some (5 / 100) ∧
        applicableRate.expected config 1 3 2024 .established =
          some (1 / 100) := by
  refine ⟨fun _ place _ =>
    if place = 1 then some (7 / 100)
    else if place = 2 then some (5 / 100)
    else some (1 / 100), ?_, ?_, ?_⟩ <;> simp [applicableRate]

theorem applicableRate_same_config_recurrence
    (config : Nat → Nat → Nat → Option Rat)
    (province place yearA yearB : Nat)
    (h : config province place yearA = config province place yearB) :
    applicableRate.expected config province place yearA .established =
      applicableRate.expected config province place yearB .established := by
  simp only [applicableRate, h]

/-- 第9条征收管理：由税务机关征收管理、依照本法、
依照税收征收管理法三项条件合取，任一被否定即不合
本条要求，任一未定且无否定项时保持未定。 -/
@[legal_model] def collectionAdministration :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_057", "2021-09-01", 9, "1"⟩,
        "城市维护建设税由税务机关依照本法和《中华人民共和国税收征收管理法》的规定征收管理"⟩
     methods := [.literal]
     conclusion := "城市维护建设税由税务机关依照本法和税收征收管理法的规定征收管理，三项条件须同时满足。"
     scopeNote := "只核第9条征收管理主体与双重法律依据；税收征收管理法的具体征管规则不在本模型内。"
     externalFacts := ["征收管理是否由税务机关实施",
       "征收管理是否依照本法规定",
       "征收管理是否依照税收征收管理法规定"] },
   fun byAuthority perThisLaw perCollectionLaw =>
     (byAuthority.and perThisLaw).and perCollectionLaw⟩

theorem collectionAdministration_established_iff
    (a b c : FactStatus) :
    collectionAdministration.expected a b c = .established ↔
      a = .established ∧ b = .established ∧ c = .established := by
  cases a <;> cases b <;> cases c <;> decide

theorem collectionAdministration_negated_iff
    (a b c : FactStatus) :
    collectionAdministration.expected a b c = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .negated := by
  cases a <;> cases b <;> cases c <;> decide

theorem collectionAdministration_undetermined :
    collectionAdministration.expected .established .established
        .undetermined = .undetermined ∧
      collectionAdministration.expected .negated .undetermined
        .undetermined = .negated := by
  exact ⟨rfl, rfl⟩

/-- 第10条法律责任三类主体并列触发：纳税人、税务机关、
税务机关工作人员任一违反本法规定，即进入依照税收征收
管理法和有关法律法规追究法律责任的范围；三类主体的
违反事实各自独立，一类确立不因其他类未定而受阻。 -/
@[legal_model] def liabilityTrigger :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_057", "2021-09-01", 10, "1"⟩,
        "纳税人、税务机关及其工作人员违反本法规定的，依照《中华人民共和国税收征收管理法》和有关法律法规的规定追究法律责任"⟩
     methods := [.literal]
     conclusion := "纳税人、税务机关或者其工作人员任一违反本法规定，即依照税收征收管理法和有关法律法规的规定追究法律责任。"
     scopeNote := "只核第10条三类主体并列的责任触发；具体责任形式与幅度由税收征收管理法和有关法律法规规定，不在本模型内。"
     externalFacts := ["纳税人是否违反本法规定",
       "税务机关是否违反本法规定",
       "税务机关工作人员是否违反本法规定"] },
   fun taxpayer authority staff =>
     (taxpayer.or authority).or staff⟩

theorem liabilityTrigger_established_iff (a b c : FactStatus) :
    liabilityTrigger.expected a b c = .established ↔
      a = .established ∨ b = .established ∨ c = .established := by
  cases a <;> cases b <;> cases c <;> decide

theorem liabilityTrigger_negated_iff (a b c : FactStatus) :
    liabilityTrigger.expected a b c = .negated ↔
      a = .negated ∧ b = .negated ∧ c = .negated := by
  cases a <;> cases b <;> cases c <;> decide

theorem liabilityTrigger_independent_subjects :
    liabilityTrigger.expected .established .undetermined
        .undetermined = .established ∧
      liabilityTrigger.expected .undetermined .undetermined
        .established = .established ∧
      liabilityTrigger.expected .undetermined .negated .negated =
        .undetermined := by
  exact ⟨rfl, rfl, rfl⟩

end CnLaw.Semantics.Economic.Taxation.MaintenanceTaxLocationAndAdministration
